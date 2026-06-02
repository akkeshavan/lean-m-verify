import LeanMVerify.TheoremProver.SafetyVerifier

/-!
# Pointer-Safety Domain Extension

Extends the abstract interpreter with a simple allocation-tracking domain
(`PtrMem`) that certifies `store` and `free` as UB-free when the pointer
operand is known to hold a freshly-allocated valid base pointer.

## Domain

`PtrMem` maps variable names to `AllocInfo` (allocation size).
`PtrMem.sound pm s` asserts that every tracked variable `x` with
`pm.get x = some info` holds a base pointer to a live block of size
`info.allocSize`.

## Safety check

`stmtSafeMem pm stmt` returns `true` when pointer-domain information is
sufficient to certify the memory access.

## Main theorems (zero sorrys)

- `stmtSafeMem_store_no_ub`: store via a tracked variable is UB-free.
- `stmtSafeMem_free_no_ub` : free via a tracked variable is UB-free.

## Limitations (not addressed here)

- `load`: requires byte-initialization tracking beyond `PtrMem`
  (fresh allocations contain `.uninit` bytes, so `loadNat` would raise
  `uninitRead`).
- `while_`: requires loop-invariant preservation for `PtrMem.sound`.
-/

namespace LeanMVerify.Analyser

open LeanMVerify.IR
open LeanMVerify.Memory

-- ===========================================================================
-- Section 1: The PtrMem domain
-- ===========================================================================

/-- Per-variable allocation metadata. -/
structure AllocInfo where
  allocSize : Nat

/-- Pointer-safety abstract domain.
    `pm x = some info` means variable `x` is known to hold a base pointer
    to a live block of exactly `info.allocSize` bytes. -/
def PtrMem := String → Option AllocInfo

def PtrMem.empty : PtrMem := fun _ => none

def PtrMem.get  (pm : PtrMem) (x : String) : Option AllocInfo := pm x

def PtrMem.set  (pm : PtrMem) (x : String) (v : Option AllocInfo) : PtrMem :=
  fun y => if y = x then v else pm y

-- ===========================================================================
-- Section 2: Soundness predicate
-- ===========================================================================

/-- `PtrMem.sound pm s` holds when every tracked variable `x` with
    `pm.get x = some info` holds a base pointer `p` to a live block `blk`
    with `blk.size = info.allocSize`, `p.offset = 0`, `p.block ≠ 0`. -/
def PtrMem.sound (pm : PtrMem) (s : State) : Prop :=
  ∀ x info, pm.get x = some info →
    ∃ p blk,
      s.env.get x = some (.ptr p) ∧
      s.mem.blocks.lookup p.block = some blk ∧
      blk.alive = true ∧
      blk.size = info.allocSize ∧
      p.offset = 0 ∧
      p.block ≠ 0

-- ===========================================================================
-- Section 3: Memory lemmas needed for the domain proofs
-- ===========================================================================

/-- Extract the value stored in a `.var` lookup. -/
private theorem evalExpr_var_some {env : VarEnv} {x : String} {v : Val}
    (h : evalExpr env (.var x) = .ok v) : env.get x = some v := by
  cases hg : env.get x with
  | none   => simp [evalExpr, hg] at h
  | some w =>
    simp [evalExpr, hg] at h
    exact congrArg some h

/-- If `PtrMem` tracks `x` as a valid `n`-byte allocation and the state is
    sound, then `validateAccess s.mem p n` succeeds where `p` is the pointer
    stored in `s.env`. -/
theorem validateAccess_of_PtrMem_sound
    (pm : PtrMem) (s : State) (x : String) (info : AllocInfo) (n : Nat)
    (hptr  : PtrMem.sound pm s)
    (hget  : pm.get x = some info)
    (hn    : n ≤ info.allocSize)
    (p     : Ptr)
    (henv  : s.env.get x = some (.ptr p)) :
    ∃ blk, validateAccess s.mem p n = .ok blk := by
  obtain ⟨p', blk, henv', hlookup, halive, hsize, hoffset, hblock⟩ := hptr x info hget
  have hp : p = p' := Val.ptr.inj (Option.some.inj (henv.symm.trans henv'))
  subst hp
  refine ⟨blk, ?_⟩
  unfold validateAccess
  rw [if_neg hblock, hlookup]
  simp [halive, hoffset, hsize, hn]

/-- If `validateAccess m p n` succeeds with some block, then `storeBytes`
    with any byte array returns `.ok`. -/
theorem storeBytes_ok_of_validateAccess
    (m : Memory) (p : Ptr) (n : Nat) (bs : Fin n → Byte) (blk : Block)
    (hva : validateAccess m p n = .ok blk) :
    ∃ m', storeBytes m p n bs = .ok m' := by
  unfold storeBytes
  -- `storeBytes` has `match hva : validateAccess m p n with`; the bound `hva` shadows ours.
  -- Use `split` to open the match; each arm gets the discriminant equation via `rename_i`.
  split
  · rename_i k heq; simp [heq] at hva
  · rename_i s heq; simp [heq] at hva
  · rename_i blk' heq
    have hblk : blk' = blk := MemResult.ok.injEq.mp (heq.symm.trans hva)
    subst hblk
    exact ⟨_, rfl⟩

/-- Given the free preconditions, `Memory.free` returns `.ok`. -/
theorem free_ok_of_conditions
    (m : Memory) (p : Ptr) (blk : Block)
    (hblock  : p.block ≠ 0)
    (hoffset : p.offset = 0)
    (hlookup : m.blocks.lookup p.block = some blk)
    (halive  : blk.alive = true) :
    ∃ m', Memory.free m p = .ok m' := by
  use { m with blocks := m.blocks.insert p.block { blk with alive := false } }
  unfold free
  rw [if_neg hblock, if_neg (show ¬ p.offset ≠ 0 from by simp [hoffset])]
  simp [hlookup, halive]

-- ===========================================================================
-- Section 4: Memory safety check
-- ===========================================================================

/-- Memory-safety check using PtrMem information.
    Only covers the pointer-validity dimension; expression-level UB is
    handled separately by `stmtSafe`. -/
def stmtSafeMem (pm : PtrMem) : Stmt → Bool
  | .store (.var x) _ n =>
      match pm.get x with
      | some info => decide (n ≤ info.allocSize)
      | none      => false
  | .store _ _ _   => false
  | .free (.var x) => (pm.get x).isSome
  | .free _        => false
  | _              => true

-- ===========================================================================
-- Section 5: Soundness theorems (zero sorrys)
-- ===========================================================================

/-- **Store safety**: if PtrMem certifies that the pointer variable `x` holds
    a valid allocation of at least `n` bytes, and expression evaluation is
    safe, then `exec (.store (.var x) valExpr n)` never raises UB. -/
theorem stmtSafeMem_store_no_ub
    (absEnv : AbsEnv) (pm : PtrMem)
    (x : String) (valExpr : Expr) (n : Nat) (s : State)
    (henv  : AbsEnv.sound s.env absEnv)
    (hptr  : PtrMem.sound pm s)
    (hsafe : stmtSafe absEnv (.store (.var x) valExpr n) = true)
    (hmem  : stmtSafeMem pm (.store (.var x) valExpr n) = true) :
    ∀ fuel k, exec fuel s (.store (.var x) valExpr n) ≠ .ub k := by
  -- Extract n ≤ info.allocSize from hmem
  simp only [stmtSafeMem] at hmem
  cases hpmx : pm.get x with
  | none      => simp [hpmx] at hmem
  | some info =>
    simp only [hpmx, decide_eq_true_eq] at hmem
    -- Extract exprSafe facts from hsafe
    simp only [stmtSafe, Bool.and_eq_true] at hsafe
    obtain ⟨hxsafe, hvsafe⟩ := hsafe
    intro fuel k h
    -- Case-split on evaluating the pointer expression
    cases hxeval : evalExpr s.env (.var x) with
    | ub k'  => exact absurd hxeval (exprSafe_no_ub s.env absEnv (.var x) henv hxsafe k')
    | err _  => simp [exec, liftMR, hxeval] at h
    | ok vp  =>
      -- Case-split on evaluating the value expression
      cases hveval : evalExpr s.env valExpr with
      | ub k'  => exact absurd hveval (exprSafe_no_ub s.env absEnv valExpr henv hvsafe k')
      | err _  => simp [exec, liftMR, hxeval, hveval] at h
      | ok vv  =>
        simp only [exec, liftMR, hxeval, hveval] at h
        -- Case-split on the types of the evaluated values
        cases hvp : vp with
        | bool _ | int _ => simp [hvp] at h
        | ptr p =>
          simp only [hvp] at h
          cases hvv : vv with
          | bool _ | ptr _ => simp [hvv] at h
          | int i =>
            simp only [hvv] at h
            -- h : liftMR (Memory.storeNat s.mem p i.toNat n) (fun m' => .ok ...) = .ub k
            -- Connect p to PtrMem tracking
            have hpenv : s.env.get x = some (.ptr p) :=
              evalExpr_var_some (hvp ▸ hxeval)
            obtain ⟨blk, hva⟩ :=
              validateAccess_of_PtrMem_sound pm s x info n hptr hpmx hmem p hpenv
            -- storeNat = storeBytes; storeBytes succeeds when validateAccess succeeds
            obtain ⟨m', hstore⟩ :=
              storeBytes_ok_of_validateAccess s.mem p n (encodeNat i.toNat n) blk hva
            simp [Memory.storeNat, hstore] at h

/-- **Free safety**: if PtrMem certifies that variable `x` holds a valid base
    pointer, then `exec (.free (.var x))` never raises UB. -/
theorem stmtSafeMem_free_no_ub
    (absEnv : AbsEnv) (pm : PtrMem)
    (x : String) (s : State)
    (henv  : AbsEnv.sound s.env absEnv)
    (hptr  : PtrMem.sound pm s)
    (hsafe : stmtSafe absEnv (.free (.var x)) = true)
    (hmem  : stmtSafeMem pm (.free (.var x)) = true) :
    ∀ fuel k, exec fuel s (.free (.var x)) ≠ .ub k := by
  simp only [stmtSafeMem] at hmem
  cases hpmx : pm.get x with
  | none      => simp [hpmx] at hmem
  | some info =>
    simp only [stmtSafe] at hsafe
    intro fuel k h
    cases hxeval : evalExpr s.env (.var x) with
    | ub k'  => exact absurd hxeval (exprSafe_no_ub s.env absEnv (.var x) henv hsafe k')
    | err _  => simp [exec, liftMR, hxeval] at h
    | ok vp  =>
      simp only [exec, liftMR, hxeval] at h
      cases hvp : vp with
      | bool _ | int _ => simp [hvp] at h
      | ptr p =>
        simp only [hvp] at h
        -- h : liftMR (Memory.free s.mem p) (fun m' => .ok ...) = .ub k
        have hpenv : s.env.get x = some (.ptr p) :=
          evalExpr_var_some (hvp ▸ hxeval)
        obtain ⟨p', blk, henv', hlookup, halive, _, hoffset, hblock⟩ := hptr x info hpmx
        have hpp : p = p' := Val.ptr.inj (Option.some.inj (hpenv.symm.trans henv'))
        subst hpp
        obtain ⟨m', hfree⟩ :=
          free_ok_of_conditions s.mem p blk hblock hoffset hlookup halive
        simp [liftMR, hfree] at h

end LeanMVerify.Analyser
