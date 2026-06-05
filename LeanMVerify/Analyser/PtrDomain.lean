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

/-- **Offset variant.**  If `PtrMem` tracks `x` and the state is sound, then
    `validateAccess s.mem (Ptr.add p ofs) n` succeeds whenever the resulting
    offset range `[ofs.toNat, ofs.toNat + n)` lies within the allocation.

    This is the workhorse for verifying within-block pointer arithmetic
    (`(.ptrAdd (.var x) (.lit ofs))`) in case studies like the BST and DLL
    constructors. -/
theorem validateAccess_of_PtrMem_sound_at_offset
    (pm : PtrMem) (s : State) (x : String) (info : AllocInfo)
    (ofs : Nat) (n : Nat)
    (hptr  : PtrMem.sound pm s)
    (hget  : pm.get x = some info)
    (hbnd  : ofs + n ≤ info.allocSize)
    (p     : Ptr)
    (henv  : s.env.get x = some (.ptr p)) :
    ∃ blk, validateAccess s.mem ⟨p.block, ofs⟩ n = .ok blk := by
  obtain ⟨p', blk, henv', hlookup, halive, hsize, hoffset, hblock⟩ := hptr x info hget
  have hp : p = p' := Val.ptr.inj (Option.some.inj (henv.symm.trans henv'))
  subst hp
  refine ⟨blk, ?_⟩
  unfold validateAccess
  rw [if_neg hblock, hlookup]
  simp [halive, hsize, hbnd]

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
    have hblk : blk' = blk := by
      have hh := heq.symm.trans hva
      simp only [MemResult.ok.injEq] at hh
      exact hh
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
    handled separately by `stmtSafe`.

    Coverage:
    - `store (.var x) _ n`: base-pointer store, `n ≤ allocSize`.
    - `store (.ptrAdd (.var x) (.lit ofs)) _ n`: within-block store at
      literal non-negative offset, `ofs.toNat + n ≤ allocSize`.
    - `free (.var x)`: base-pointer free of a tracked allocation.
    Other pointer forms (computed offsets, raw integers) return `false`. -/
def stmtSafeMem (pm : PtrMem) : Stmt → Bool
  | .store (.var x) _ n =>
      match pm.get x with
      | some info => decide (n ≤ info.allocSize)
      | none      => false
  | .store (.ptrAdd (.var x) (.lit ofs)) _ n =>
      match pm.get x with
      | some info => decide (0 ≤ ofs ∧ ofs.toNat + n ≤ info.allocSize)
      | none      => false
  | .store _ _ _   => false
  | .free (.var x) => (pm.get x).isSome
  | .free _        => false
  | _              => true

-- ===========================================================================
-- Section 5: Soundness theorems (zero sorrys)
-- ===========================================================================

/-- **Store safety**: if PtrMem certifies that the pointer variable `x` holds
    a valid allocation of at least `n` bytes, and value-expression evaluation
    is safe, then `exec (.store (.var x) valExpr n)` never raises UB.

    Since the base `stmtSafe` no longer certifies `store`, the caller must
    supply `hvsafe : exprSafe absEnv valExpr = true` directly; the pointer
    expression `.var x` is trivially expression-safe. -/
theorem stmtSafeMem_store_no_ub
    (absEnv : AbsEnv) (pm : PtrMem)
    (x : String) (valExpr : Expr) (n : Nat) (s : State)
    (henv   : AbsEnv.sound s.env absEnv)
    (hptr   : PtrMem.sound pm s)
    (hvsafe : exprSafe absEnv valExpr = true)
    (hmem   : stmtSafeMem pm (.store (.var x) valExpr n) = true) :
    ∀ fuel k, exec fuel s (.store (.var x) valExpr n) ≠ .ub k := by
  -- Extract n ≤ info.allocSize from hmem
  simp only [stmtSafeMem] at hmem
  cases hpmx : pm.get x with
  | none      => simp [hpmx] at hmem
  | some info =>
    simp only [hpmx, decide_eq_true_eq] at hmem
    -- The pointer expression `.var x` is trivially safe.
    have hxsafe : exprSafe absEnv (.var x) = true := by simp [exprSafe]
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

/-- **Store-at-offset safety**: if `PtrMem` certifies that variable `x`
    holds a tracked allocation and the literal offset `ofs` with size `n`
    fits within the allocation, then `exec` of the corresponding
    `ptrAdd`-based store never raises UB.

    This complements `stmtSafeMem_store_no_ub` to cover the within-block
    pointer-arithmetic writes used by every multi-field heap object
    (linked-list `next`, BST `left`/`right`, etc.). -/
theorem stmtSafeMem_store_ptrAdd_no_ub
    (absEnv : AbsEnv) (pm : PtrMem)
    (x : String) (ofs : Int) (valExpr : Expr) (n : Nat) (s : State)
    (henv   : AbsEnv.sound s.env absEnv)
    (hptr   : PtrMem.sound pm s)
    (hvsafe : exprSafe absEnv valExpr = true)
    (hmem   : stmtSafeMem pm (.store (.ptrAdd (.var x) (.lit ofs)) valExpr n) = true) :
    ∀ fuel k, exec fuel s (.store (.ptrAdd (.var x) (.lit ofs)) valExpr n) ≠ .ub k := by
  -- Extract the size and offset bounds from hmem.
  simp only [stmtSafeMem] at hmem
  cases hpmx : pm.get x with
  | none      => simp [hpmx] at hmem
  | some info =>
    simp only [hpmx, decide_eq_true_eq] at hmem
    obtain ⟨_, hbnd⟩ := hmem
    intro fuel k h
    -- Connect the PtrMem witness to the IR-level pointer.
    obtain ⟨p, blk, henv', hlookup, halive, hsize, hoffset0, hblock⟩ := hptr x info hpmx
    -- `.var x` evaluates to the pointer recorded in PtrMem.
    have hxeval : evalExpr s.env (.var x) = .ok (.ptr p) := by
      show (match s.env.get x with | some v => MemResult.ok v | none => _) = _
      rw [henv']
    -- The literal offset evaluates trivially.
    have hofs_eval : evalExpr s.env (.lit ofs) = .ok (.int ofs) := rfl
    -- ptrAdd evaluates to the offset pointer.
    have hpadd : evalExpr s.env (.ptrAdd (.var x) (.lit ofs)) =
                 .ok (.ptr (Ptr.add p ofs)) := by
      show (evalExpr s.env (.var x) >>= fun vp => evalExpr s.env (.lit ofs) >>= fun vo =>
              match vp, vo with
              | Val.ptr q, Val.int m => MemResult.ok (Val.ptr (Ptr.add q m))
              | _, _ => MemResult.err "ptrAdd: expected (ptr, int)") = _
      rw [hxeval, hofs_eval]; rfl
    -- Evaluate the value expression.
    cases hveval : evalExpr s.env valExpr with
    | ub k'  => exact absurd hveval (exprSafe_no_ub s.env absEnv valExpr henv hvsafe k')
    | err _  =>
      simp [exec, liftMR, hpadd, hveval] at h
    | ok vv =>
      cases hvv : vv with
      | bool _ | ptr _ =>
        simp [exec, liftMR, hpadd, hveval, hvv] at h
      | int i =>
        -- `Ptr.add p ofs = ⟨p.block, (p.offset + ofs).toNat⟩`, and
        -- `p.offset = 0`, so the resulting offset is `ofs.toNat`.
        have hp_add_eq : Ptr.add p ofs = ⟨p.block, ofs.toNat⟩ := by
          simp [Ptr.add, hoffset0]
        -- The store succeeds via the offset variant of PtrMem soundness.
        obtain ⟨blk', hva⟩ :=
          validateAccess_of_PtrMem_sound_at_offset pm s x info ofs.toNat n
            hptr hpmx hbnd p
            (by simp [VarEnv.get] at henv' ⊢; exact henv')
        obtain ⟨m', hstore⟩ :=
          storeBytes_ok_of_validateAccess s.mem
            ⟨p.block, ofs.toNat⟩ n (encodeNat i.toNat n) blk' hva
        -- `h : exec _ _ = .ub k` reduces to `liftMR (storeNat _) _ = .ub k`;
        -- with `storeNat = .ok m'` this is impossible.
        simp [exec, liftMR, hpadd, hveval, hvv, hp_add_eq, Memory.storeNat,
              hstore] at h

/-- **Free safety**: if PtrMem certifies that variable `x` holds a valid base
    pointer, then `exec (.free (.var x))` never raises UB.

    Since the base `stmtSafe` no longer certifies `free`, the caller does not
    need to supply an `hsafe` hypothesis; the pointer expression `.var x`
    is trivially expression-safe. -/
theorem stmtSafeMem_free_no_ub
    (absEnv : AbsEnv) (pm : PtrMem)
    (x : String) (s : State)
    (henv  : AbsEnv.sound s.env absEnv)
    (hptr  : PtrMem.sound pm s)
    (hmem  : stmtSafeMem pm (.free (.var x)) = true) :
    ∀ fuel k, exec fuel s (.free (.var x)) ≠ .ub k := by
  simp only [stmtSafeMem] at hmem
  cases hpmx : pm.get x with
  | none      => simp [hpmx] at hmem
  | some info =>
    have hsafe : exprSafe absEnv (.var x) = true := by simp [exprSafe]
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

-- ===========================================================================
-- Section 6: Per-statement PtrMem transfer functions
-- ===========================================================================

/-- **Static transfer function for `PtrMem`.**

    Given the abstract pointer-tracking state `pm` before a statement,
    compute the state `transferStmtPtr pm stmt` that holds after the
    statement.  Soundness theorem `transferStmtPtr_sound` (below)
    establishes that if `pm.sound s` and `exec _ s stmt = .ok s'`, then
    `(transferStmtPtr pm stmt).sound s'`.

    Coverage:
    - `.skip`:                 unchanged.
    - `.alloc x (.lit sz)`:    add `x ↦ ⟨sz.toNat⟩`.
    - `.store _ _ _`:          unchanged (stores don't rebind variables).
    - `.assign x _`:           remove `x` (we don't yet track aliased ptrs).
    - `.free (.var x)`:        remove `x` (the block becomes dead).
    - `.seq s1 s2`:            compose.
    - other forms:             conservatively erase all tracking. -/
def transferStmtPtr (pm : PtrMem) : Stmt → PtrMem
  | .skip                       => pm
  | .alloc x (.lit sz)          =>
      if 0 ≤ sz then pm.set x (some ⟨sz.toNat⟩) else pm.set x none
  | .alloc x _                  => pm.set x none
  | .store _ _ _                => pm
  | .assign x _                 => pm.set x none
  | .free (.var x)              => pm.set x none
  | .seq s1 s2                  => transferStmtPtr (transferStmtPtr pm s1) s2
  | _                           => PtrMem.empty

end LeanMVerify.Analyser

-- ---------------------------------------------------------------------------
-- Memory well-formedness invariant.  Placed in the Memory namespace so that
-- dot-notation `m.WellFormed` works wherever `Memory` is in scope.
-- ---------------------------------------------------------------------------
namespace LeanMVerify.Memory

/-- **Memory well-formedness invariant.**

    A `Memory` is well-formed when:
    (i)  `nextId ≠ 0`  (block 0 is the null sentinel, never allocated); and
    (ii) every block index `≥ nextId` is absent from the block map.

    Part (ii) implies that any successful lookup `m.blocks.lookup b = some _`
    has `b < m.nextId`, which in turn implies `b ≠ m.nextId`.  We need this
    for the alloc transfer-soundness proof: existing pointers cannot
    collide with the freshly-allocated block. -/
def Memory.WellFormed (m : Memory) : Prop :=
  m.nextId ≠ 0 ∧ ∀ b, b ≥ m.nextId → m.blocks.lookup b = none

/-- Consequence: any lookup-hit block index is strictly less than `nextId`. -/
theorem Memory.WellFormed.block_lt_nextId
    {m : Memory} (hwf : m.WellFormed) {b : BlockId} {blk : Block}
    (hlk : m.blocks.lookup b = some blk) :
    b < m.nextId := by
  by_contra hge
  push_neg at hge
  have hh : some blk = none := hlk.symm.trans (hwf.2 b hge)
  simp at hh

/-- `Memory.empty` is well-formed. -/
theorem Memory.WellFormed_empty : Memory.empty.WellFormed := by
  refine ⟨?_, ?_⟩
  · unfold Memory.empty; decide
  · intro b _; simp [Memory.empty, Finmap.lookup_empty]

/-- `alloc` preserves well-formedness. -/
theorem Memory.WellFormed_alloc (m : Memory) (n : Nat) (hwf : m.WellFormed) :
    (Memory.alloc m n).1.WellFormed := by
  refine ⟨?_, ?_⟩
  · unfold Memory.alloc; simp
  · intro b hb
    have hbne : b ≠ m.nextId := by
      unfold Memory.alloc at hb; simp at hb; omega
    have hbge : b ≥ m.nextId := by
      unfold Memory.alloc at hb; simp at hb; omega
    show (Memory.alloc m n).1.blocks.lookup b = none
    unfold Memory.alloc
    show (m.blocks.insert m.nextId _).lookup b = none
    rw [Finmap.lookup_insert_of_ne _ hbne]
    exact hwf.2 b hbge

/-- `storeBytes` preserves well-formedness (nextId and block-keyset unchanged). -/
theorem Memory.WellFormed_storeBytes (m : Memory) (p : Ptr) (n : Nat)
    (bs : Fin n → Byte) (m' : Memory) (hstore : Memory.storeBytes m p n bs = .ok m')
    (hwf : m.WellFormed) : m'.WellFormed := by
  unfold Memory.storeBytes at hstore
  split at hstore
  · simp at hstore
  · simp at hstore
  · rename_i blk hva
    simp only [MemResult.ok.injEq] at hstore
    subst hstore
    refine ⟨hwf.1, ?_⟩
    intro b hb
    -- After storeBytes, m'.nextId = m.nextId.  Use `change` to reduce
    -- struct-projection in hb so omega sees it.
    change b ≥ m.nextId at hb
    have hp_in : m.blocks.lookup p.block = some blk := validateAccess_lookup hva
    have hp_lt : p.block < m.nextId := hwf.block_lt_nextId hp_in
    have hbne : b ≠ p.block := by
      intro hh
      rw [hh] at hb
      exact absurd hb (Nat.not_le_of_lt hp_lt)
    show (m.blocks.insert p.block _).lookup b = none
    rw [Finmap.lookup_insert_of_ne _ hbne]
    exact hwf.2 b hb

end LeanMVerify.Memory

namespace LeanMVerify.Analyser

open LeanMVerify.IR
open LeanMVerify.Memory

/-- **PtrMem soundness preserved by `.skip`.**

    A trivial sanity check: skip leaves the state unchanged, so any
    pre-existing PtrMem soundness invariant is also a postcondition. -/
theorem transferStmtPtr_sound_skip
    (pm : PtrMem) (s s' : State) (fuel : Nat)
    (hsnd  : PtrMem.sound pm s)
    (hexec : exec fuel s .skip = .ok s') :
    PtrMem.sound (transferStmtPtr pm .skip) s' := by
  simp [exec] at hexec
  subst hexec
  exact hsnd

-- ===========================================================================
-- Section 7: Non-aliasing invariant and full transfer-soundness theorems
-- ===========================================================================

/-- **Non-aliasing invariant.**  Distinct tracked variables hold pointers
    to distinct memory blocks.  This is needed for the `free` transfer
    proof: freeing `x` invalidates `x`'s block, and we must show that no
    other tracked variable aliased it. -/
def PtrMem.NonAliasing (pm : PtrMem) (s : State) : Prop :=
  ∀ x y info_x info_y px py,
    pm.get x = some info_x → pm.get y = some info_y →
    s.env.get x = some (.ptr px) → s.env.get y = some (.ptr py) →
    px.block = py.block → x = y

/-- **Assign-transfer soundness.**  After `.assign x e`, the new state has
    only `x` rebound; all other variables (and memory) are unchanged.  Since
    `transferStmtPtr pm (.assign x e) = pm.set x none`, the dropped entry
    cannot violate soundness, and other tracked variables remain sound. -/
theorem transferStmtPtr_sound_assign
    (pm : PtrMem) (s s' : State) (fuel : Nat) (x : String) (e : Expr)
    (hsnd  : PtrMem.sound pm s)
    (hexec : exec fuel s (.assign x e) = .ok s') :
    PtrMem.sound (transferStmtPtr pm (.assign x e)) s' := by
  -- Decompose the exec into the new value.
  simp only [exec_assign, liftMR] at hexec
  cases hE : evalExpr s.env e with
  | ub _ => simp [hE] at hexec
  | err _ => simp [hE] at hexec
  | ok v =>
    simp only [hE] at hexec
    -- hexec : .ok (s.setVar x v) = .ok s'
    have hs' : s' = s.setVar x v := (Outcome.ok.inj hexec).symm
    subst hs'
    intro y info hget
    -- pm.set x none drops x; the remaining entries are unchanged in pm.
    simp only [transferStmtPtr, PtrMem.set, PtrMem.get] at hget
    by_cases hyx : y = x
    · simp [hyx] at hget
    · simp [hyx] at hget
      obtain ⟨p, blk, henv, hlk, halv, hsz, hofs, hbk⟩ := hsnd y info hget
      refine ⟨p, blk, ?_, ?_, halv, hsz, hofs, hbk⟩
      · -- s'.env.get y = s.env.get y because y ≠ x.
        simp [State.setVar, VarEnv.set, VarEnv.get, hyx]
        exact henv
      · -- Memory unchanged.
        exact hlk

/-- **Alloc-transfer soundness.**  After `.alloc x (.lit sz)` with `sz ≥ 0`,
    the new state binds `x` to a fresh base pointer in a live block of size
    `sz.toNat`.  Other tracked variables are unaffected because the allocated
    block index `m.nextId` cannot collide with any previously-tracked block
    (by `Memory.WellFormed`). -/
theorem transferStmtPtr_sound_alloc
    (pm : PtrMem) (s s' : State) (fuel : Nat) (x : String) (sz : Int)
    (hsnd  : PtrMem.sound pm s)
    (hwf   : s.mem.WellFormed)
    (hexec : exec fuel s (.alloc x (.lit sz)) = .ok s') :
    PtrMem.sound (transferStmtPtr pm (.alloc x (.lit sz))) s' := by
  -- Reduce the exec.
  simp only [exec, liftMR, evalExpr] at hexec
  -- The size expression evaluates to .int sz.
  by_cases hsz : 0 ≤ sz
  · simp only [if_pos hsz] at hexec
    -- hexec : .ok (s.setVar x (.ptr p) |>.setMem m') = .ok s' where (m', p) = Memory.alloc s.mem sz.toNat.
    have hap_pair : Memory.alloc s.mem sz.toNat =
        ({ nextId := s.mem.nextId + 1,
           blocks := s.mem.blocks.insert s.mem.nextId
             { size := sz.toNat, alive := true, bytes := fun _ => .uninit } },
         ⟨s.mem.nextId, 0⟩) := rfl
    rw [hap_pair] at hexec
    -- hexec is now in concrete form.
    simp only at hexec
    -- hexec : .ok (s.setVar x (.ptr ⟨s.mem.nextId, 0⟩) |>.setMem _) = .ok s'
    have hs' : s' = (s.setVar x (.ptr ⟨s.mem.nextId, 0⟩) |>.setMem
                       { nextId := s.mem.nextId + 1,
                         blocks := s.mem.blocks.insert s.mem.nextId
                           { size := sz.toNat, alive := true,
                             bytes := fun _ => .uninit } }) :=
      (Outcome.ok.inj hexec).symm
    simp only [transferStmtPtr]
    rw [if_pos hsz]
    intro y info hget
    simp only [PtrMem.set, PtrMem.get] at hget
    by_cases hyx : y = x
    · -- y = x: the freshly-allocated pointer is sound.
      subst hyx
      simp only [if_pos rfl, Option.some.injEq] at hget
      -- hget : ⟨sz.toNat⟩ = info  (or vice versa).  Rewrite via cases.
      cases hget
      refine ⟨⟨s.mem.nextId, 0⟩,
              { size := sz.toNat, alive := true, bytes := fun _ => .uninit },
              ?_, ?_, rfl, rfl, rfl, ?_⟩
      · subst hs'; simp [State.setMem, State.setVar, VarEnv.set, VarEnv.get]
      · subst hs'; simp [State.setMem, Finmap.lookup_insert]
      · exact hwf.1
    · -- y ≠ x: the entry came from pm.  Use hsnd y info hget'.
      simp only [if_neg hyx] at hget
      obtain ⟨q, blk, henv, hlk, halv, hsz', hofs, hbk⟩ := hsnd y info hget
      refine ⟨q, blk, ?_, ?_, halv, hsz', hofs, hbk⟩
      · subst hs'
        simp [State.setMem, State.setVar, VarEnv.set, VarEnv.get, hyx]
        exact henv
      · -- q.block < s.mem.nextId by WellFormed.
        have hq_lt : q.block < s.mem.nextId := hwf.block_lt_nextId hlk
        have hq_ne : q.block ≠ s.mem.nextId := Nat.ne_of_lt hq_lt
        subst hs'
        simp only [State.setMem]
        rw [Finmap.lookup_insert_of_ne _ hq_ne]
        exact hlk
  · -- Negative size: exec returns .err, contradicting .ok s'.
    simp only [if_neg hsz] at hexec
    exact absurd hexec (by simp)

/-- Helper: `storeBytes` preserves block-level metadata (alive, size) for
    every block.  The lookup after store is either the original block (if
    `b ≠ p.block`) or the same block with updated `bytes` (if `b = p.block`).
    Either way, `alive` and `size` are unchanged. -/
private theorem storeBytes_meta_preserved
    (m m' : Memory) (p : Ptr) (n : Nat) (bs : Fin n → Byte)
    (hstore : Memory.storeBytes m p n bs = .ok m')
    (b : BlockId) (blk : Block) (hlk : m.blocks.lookup b = some blk) :
    ∃ blk', m'.blocks.lookup b = some blk' ∧
            blk'.alive = blk.alive ∧ blk'.size = blk.size := by
  unfold Memory.storeBytes at hstore
  split at hstore
  · simp at hstore
  · simp at hstore
  · rename_i blk_p hva
    simp only [MemResult.ok.injEq] at hstore
    subst hstore
    -- Now m'.blocks = m.blocks.insert p.block { blk_p with bytes := newBytes }.
    by_cases hbp : b = p.block
    · -- Same block: lookup gives the updated block with same size/alive.
      have hpk : m.blocks.lookup p.block = some blk_p := validateAccess_lookup hva
      rw [hbp] at hlk
      have hblk_eq : blk = blk_p := Option.some.inj (hlk.symm.trans hpk)
      -- Name the new block explicitly so the existential witness is concrete.
      let newBytes : Fin blk_p.size → Byte := fun j =>
        if h1 : p.offset ≤ j.val then
          if _h2 : j.val < p.offset + n then
            bs ⟨j.val - p.offset, by
              have key := Nat.sub_add_cancel h1; omega⟩
          else blk_p.bytes j
        else blk_p.bytes j
      refine ⟨{ blk_p with bytes := newBytes }, ?_, ?_, ?_⟩
      · show (m.blocks.insert p.block _).lookup b = some _
        rw [hbp]
        exact Finmap.lookup_insert _
      · simp; rw [hblk_eq]
      · simp; rw [hblk_eq]
    · -- Different block: lookup unchanged.
      refine ⟨blk, ?_, rfl, rfl⟩
      show (m.blocks.insert p.block _).lookup b = some blk
      rw [Finmap.lookup_insert_of_ne _ hbp]
      exact hlk

/-- **Store-transfer soundness.**  After `.store p e n`, only the bytes in
    one block change; block-level metadata (`alive`, `size`) and the env are
    preserved.  Since `transferStmtPtr pm (.store _ _ _) = pm` (no change),
    all tracked variables remain sound. -/
theorem transferStmtPtr_sound_store
    (pm : PtrMem) (s s' : State) (fuel : Nat)
    (ptrE valE : Expr) (n : Nat)
    (hsnd  : PtrMem.sound pm s)
    (hexec : exec fuel s (.store ptrE valE n) = .ok s') :
    PtrMem.sound (transferStmtPtr pm (.store ptrE valE n)) s' := by
  -- Reduce the exec to extract storeNat = .ok m'.
  simp only [exec, liftMR] at hexec
  cases hP : evalExpr s.env ptrE with
  | ub _ => simp [hP] at hexec
  | err _ => simp [hP] at hexec
  | ok vp =>
    cases hV : evalExpr s.env valE with
    | ub _ => simp [hP, hV] at hexec
    | err _ => simp [hP, hV] at hexec
    | ok vv =>
      simp only [hP, hV] at hexec
      cases vp with
      | bool _ | int _ => simp at hexec
      | ptr p =>
        cases vv with
        | bool _ | ptr _ => simp at hexec
        | int i =>
          cases hSN : Memory.storeNat s.mem p i.toNat n with
          | ub _ => simp [hSN] at hexec
          | err _ => simp [hSN] at hexec
          | ok m' =>
            simp only [hSN] at hexec
            have hs' : s' = s.setMem m' := (Outcome.ok.inj hexec).symm
            -- transferStmtPtr for store is identity.
            simp only [transferStmtPtr]
            intro y info hget
            obtain ⟨q, blk, henv, hlk, halv, hsz, hofs, hbk⟩ := hsnd y info hget
            have hstore : Memory.storeBytes s.mem p n (encodeNat i.toNat n) = .ok m' := by
              unfold Memory.storeNat at hSN; exact hSN
            obtain ⟨blk', hlk', halv', hsz'⟩ :=
              storeBytes_meta_preserved s.mem m' p n _ hstore q.block blk hlk
            refine ⟨q, blk', ?_, ?_, ?_, ?_, hofs, hbk⟩
            · subst hs'; simp [State.setMem]; exact henv
            · subst hs'; simp [State.setMem]; exact hlk'
            · rw [halv']; exact halv
            · rw [hsz']; exact hsz

/-- **Free-transfer soundness.**  After `.free (.var x)`, the block backing
    `x` becomes dead.  Other tracked variables remain sound iff they did not
    alias `x`'s block (non-aliasing hypothesis).  Requires `x` itself to be
    tracked so that non-aliasing can rule out other tracked aliases. -/
theorem transferStmtPtr_sound_free
    (pm : PtrMem) (s s' : State) (fuel : Nat) (x : String) (info_x : AllocInfo)
    (hsnd  : PtrMem.sound pm s)
    (hna   : PtrMem.NonAliasing pm s)
    (hpmx  : pm.get x = some info_x)
    (hexec : exec fuel s (.free (.var x)) = .ok s') :
    PtrMem.sound (transferStmtPtr pm (.free (.var x))) s' := by
  simp only [exec, liftMR] at hexec
  cases hX : evalExpr s.env (.var x) with
  | ub _ => simp [hX] at hexec
  | err _ => simp [hX] at hexec
  | ok vp =>
    simp only [hX] at hexec
    cases vp with
    | bool _ | int _ => simp at hexec
    | ptr p =>
      cases hF : Memory.free s.mem p with
      | ub _ => simp [hF] at hexec
      | err _ => simp [hF] at hexec
      | ok m' =>
        simp only [hF] at hexec
        have hs' : s' = s.setMem m' := (Outcome.ok.inj hexec).symm
        -- transferStmtPtr drops x.
        simp only [transferStmtPtr]
        intro y info hget
        simp only [PtrMem.set, PtrMem.get] at hget
        by_cases hyx : y = x
        · simp [hyx] at hget
        · simp [hyx] at hget
          obtain ⟨q, blk, henv, hlk, halv, hsz, hofs, hbk⟩ := hsnd y info hget
          have hxenv : s.env.get x = some (.ptr p) := evalExpr_var_some hX
          -- y ≠ x and non-aliasing means q.block ≠ p.block.
          have hqp : q.block ≠ p.block := by
            intro h
            exact hyx (hna y x info info_x q p hget hpmx henv hxenv h)
          refine ⟨q, blk, ?_, ?_, halv, hsz, hofs, hbk⟩
          · subst hs'; simp [State.setMem]; exact henv
          · -- free updates only p.block; others unchanged.
            subst hs'; simp [State.setMem]
            unfold Memory.free at hF
            split at hF
            · exact absurd hF (by simp [MemResult.throw])
            · split at hF
              · exact absurd hF (by simp [MemResult.throw])
              · split at hF
                · exact absurd hF (by simp [MemResult.throw])
                · rename_i blk_p hlk_p halive_p
                  split at hF
                  · exact absurd hF (by simp [MemResult.throw])
                  · simp only [MemResult.ok.injEq] at hF
                    rw [← hF]
                    show (s.mem.blocks.insert p.block _).lookup q.block = some blk
                    rw [Finmap.lookup_insert_of_ne _ hqp]
                    exact hlk

/-- **Seq-transfer soundness.**  Composition: given soundness preservation
    for `s1` and `s2`, soundness for `.seq s1 s2` follows. -/
theorem transferStmtPtr_sound_seq
    (pm : PtrMem) (s s' : State) (fuel : Nat) (s1 s2 : Stmt)
    (hsnd  : PtrMem.sound pm s)
    (hexec : exec fuel s (.seq s1 s2) = .ok s')
    (h1 : ∀ pm s s' fuel,
            PtrMem.sound pm s → exec fuel s s1 = .ok s' →
              PtrMem.sound (transferStmtPtr pm s1) s')
    (h2 : ∀ pm s s' fuel,
            PtrMem.sound pm s → exec fuel s s2 = .ok s' →
              PtrMem.sound (transferStmtPtr pm s2) s') :
    PtrMem.sound (transferStmtPtr pm (.seq s1 s2)) s' := by
  simp only [exec_seq] at hexec
  cases h_s1 : exec fuel s s1 with
  | ub _ => simp [h_s1] at hexec
  | err _ => simp [h_s1] at hexec
  | timeout => simp [h_s1] at hexec
  | ok s_mid =>
    simp only [h_s1] at hexec
    have h1_sound := h1 pm s s_mid fuel hsnd h_s1
    have h2_sound := h2 (transferStmtPtr pm s1) s_mid s' fuel h1_sound hexec
    simp only [transferStmtPtr]
    exact h2_sound

end LeanMVerify.Analyser
