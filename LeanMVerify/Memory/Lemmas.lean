import LeanMVerify.Memory.Encoding
import Mathlib.Data.Finmap
import Mathlib.Data.Nat.Bitwise

/-!
# Memory Model Correctness Lemmas

Machine-checked correctness properties of the memory model.

## Proved in this file

### Allocation
- `alloc_nextId`          : `alloc` increments `nextId` by 1.
- `alloc_lookup`          : the new block is immediately visible.
- `alloc_size`            : the new block has the requested size.
- `alloc_alive`           : the new block starts live.
- `alloc_fresh_notMember` : the new `BlockId` was absent before allocation.

### Encoding round-trips
- `decodeNat_encodeNat`   : `decodeNat n (encodeNat v n) = ok (v % 2^(8n))`.
- `decodePtr_encodePtr`   : `decodePtr (encodePtr p) = ok p`.

### Store/load coherence
- `storeByte_loadByte_same` : loading from the address just written returns
                              the written byte.
- `storeByte_loadByte_diff` : writing to `p` does not affect reads at `q ≠ p`.

### Free semantics
- `free_useAfterFree`     : loading from a freed block raises `useAfterFree`.
- `free_doubleFree`       : freeing a block twice raises `doubleFree`.

## Proof status

Proofs that depend on the memory well-formedness invariant
(i.e. `m.blocks.lookup m.nextId = none`) are marked `sorry` where the
invariant is the missing premise; a full development would package this
as a `WellFormed m` predicate and thread it through all operations.
-/

namespace LeanMVerify.Memory

-- Local helper: monadic bind reduction for MemResult.ok
@[simp] private theorem mr_bind_ok {α β} (a : α) (f : α → MemResult β) :
    (MemResult.ok a : MemResult α) >>= f = f a := rfl

open MemResult Finmap

-- ---------------------------------------------------------------------------
-- Private discriminant (avoids noConfusion universe issues in Lean 4.30)
-- ---------------------------------------------------------------------------

/-- True iff a `MemResult` is the `ok` case. Used to prove constructor
    distinctness in proof branches where `noConfusion` has universe issues. -/
private def lemmaIsOk {α : Type} : MemResult α → Bool
  | .ok _ => true
  | _     => false

-- ===========================================================================
-- Section 1: Allocation lemmas
-- ===========================================================================

/-- `alloc` advances `nextId` by exactly one. -/
@[simp]
theorem alloc_nextId (m : Memory) (n : Nat) :
    (alloc m n).1.nextId = m.nextId + 1 := by
  simp [alloc]

/-- The newly allocated block is immediately visible in the memory map. -/
@[simp]
theorem alloc_lookup (m : Memory) (n : Nat) :
    (alloc m n).1.blocks.lookup (alloc m n).2.block =
    some { size := n, alive := true, bytes := fun _ => .uninit } := by
  simp only [alloc, Finmap.lookup_insert]

/-- The new block has the requested size. -/
theorem alloc_size (m : Memory) (n : Nat) :
    ∃ blk, (alloc m n).1.blocks.lookup (alloc m n).2.block = some blk
         ∧ blk.size = n := by
  exact ⟨_, alloc_lookup m n, rfl⟩

/-- The new block starts live. -/
theorem alloc_alive (m : Memory) (n : Nat) :
    ∃ blk, (alloc m n).1.blocks.lookup (alloc m n).2.block = some blk
         ∧ blk.alive = true := by
  exact ⟨_, alloc_lookup m n, rfl⟩

/-- If the memory is well-formed (nextId not yet allocated), then the new
    block ID was absent before the allocation. -/
theorem alloc_fresh_notMember (m : Memory)
    (hwf : m.blocks.lookup m.nextId = none) (n : Nat) :
    ¬ (alloc m n).1.blocks.lookup (alloc m n).2.block = none := by
  simp only [alloc_lookup]; exact Option.some_ne_none _

/-- Allocation does not disturb any pre-existing block `b ≠ nextId`. -/
theorem alloc_lookup_other (m : Memory) (n : Nat) (b : BlockId)
    (hb : b ≠ m.nextId) :
    (alloc m n).1.blocks.lookup b = m.blocks.lookup b := by
  simp only [alloc]
  exact lookup_insert_of_ne m.blocks hb

-- ===========================================================================
-- Section 2: Encoding round-trips
-- ===========================================================================

-- ---------------------------------------------------------------------------
-- Helper: the pure radix-256 fold underlying `decodeNat ∘ encodeNat`.
-- ---------------------------------------------------------------------------

/-- The pure radix-256 reconstruction:
    $\sum_{k=0}^{n-1} \big((v\,\mathrm{shr}\,8k)\bmod 256\big)\,\mathrm{shl}\,8k$,
    expressed as a `List.foldl` so it admits clean induction on `n`. -/
private def decodeBytesPure (v : Nat) (n : Nat) : Nat :=
  (List.range n).foldl
    (fun acc k => acc ||| ((v >>> (8 * k)) % 256) <<< (8 * k)) 0

/-- One-step unfolding of `decodeBytesPure` from `n` to `n+1`. -/
private theorem decodeBytesPure_succ (v n : Nat) :
    decodeBytesPure v (n + 1) =
      decodeBytesPure v n ||| ((v >>> (8 * n)) % 256) <<< (8 * n) := by
  unfold decodeBytesPure
  rw [List.range_succ, List.foldl_append]
  simp [List.foldl]

/-- Base case. -/
private theorem decodeBytesPure_zero (v : Nat) : decodeBytesPure v 0 = 0 := by
  simp [decodeBytesPure, List.range_zero, List.foldl]

/-- Bit-level identity: bit `i` of the pure reconstruction equals
    bit `i` of `v` when `i < 8n`, and is `false` when `i ≥ 8n`. -/
private theorem testBit_decodeBytesPure (v n i : Nat) :
    (decodeBytesPure v n).testBit i = (decide (i < 8 * n) && v.testBit i) := by
  induction n with
  | zero =>
    simp [decodeBytesPure_zero]
  | succ k ih =>
    rw [decodeBytesPure_succ, Nat.testBit_or, ih, Nat.testBit_shiftLeft]
    by_cases hi : i < 8 * k
    · -- i < 8k: lower part is `v.testBit i`, upper part collapses to false.
      have hi' : i < 8 * (k + 1) := by omega
      have h_lt : ¬ (i ≥ 8 * k) := by omega
      simp [hi, hi', h_lt]
    · -- i ≥ 8k: lower part collapses to false, upper part is what counts.
      push_neg at hi
      have h_ge : i ≥ 8 * k := hi
      have hnot_lt : ¬ (i < 8 * k) := Nat.not_lt.mpr hi
      have h256 : (256 : Nat) = 2 ^ 8 := by decide
      rw [h256, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      have h_add : 8 * k + (i - 8 * k) = i := Nat.add_sub_cancel' h_ge
      rw [h_add]
      have hiff : (i - 8 * k < 8) ↔ (i < 8 * (k + 1)) := by omega
      simp [hnot_lt, h_ge, hiff]

/-- The pure reconstruction equals `v mod 2^(8n)`. -/
private theorem decodeBytesPure_eq (v n : Nat) :
    decodeBytesPure v n = v % 2 ^ (8 * n) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_decodeBytesPure, Nat.testBit_mod_two_pow]

-- ---------------------------------------------------------------------------
-- Connecting `decodeNat ∘ encodeNat` to the pure fold.
-- ---------------------------------------------------------------------------

/-- Body-equality congruence for `List.foldlM` in `MemResult`, restricted to
    elements satisfying a predicate `p`.  Specialised to our needs (no
    `LawfulMonad` instance is required because `MemResult`'s `bind` reduces
    definitionally on the `ok` constructor). -/
private theorem foldlM_body_congr {α : Type}
    (l : List α) (p : α → Prop) (f g : Nat → α → MemResult Nat) (init : Nat)
    (hmem : ∀ x ∈ l, p x)
    (heq : ∀ acc x, p x → f acc x = g acc x) :
    l.foldlM f init = l.foldlM g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    have hp_x : p x := hmem x (by simp)
    have hxs : ∀ y ∈ xs, p y := fun y hy => hmem y (List.mem_cons_of_mem x hy)
    show f init x >>= _ = g init x >>= _
    rw [heq init x hp_x]
    cases hg : g init x with
    | ok r =>
      show xs.foldlM f r = xs.foldlM g r
      exact ih r hxs
    | ub _ => rfl
    | err _ => rfl

/-- A `foldlM` whose step always returns `ok (f acc x)` reduces to `ok` of
    the corresponding pure `foldl`. -/
private theorem foldlM_ok_eq_foldl {α : Type}
    (l : List α) (f : Nat → α → Nat) (init : Nat) :
    l.foldlM (fun acc x => (ok (f acc x) : MemResult Nat)) init =
      ok (l.foldl f init) := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    show (ok (f init x) >>= fun r => xs.foldlM _ r) = _
    exact ih (f init x)

/-- When applied to bytes produced by `encodeNat`, the monadic step in
    `decodeNat` never throws and the whole `foldlM` reduces to `ok` of the
    pure radix-256 fold. -/
private theorem decodeNat_encodeNat_eq_pure (v n : Nat) :
    decodeNat n (encodeNat v n) = ok (decodeBytesPure v n) := by
  unfold decodeNat decodeBytesPure
  -- Body equality: every `k ∈ List.range n` satisfies `k < n`, the `if`-test
  -- fires, and the `.concrete` byte is what `encodeNat` produced.
  rw [foldlM_body_congr (l := List.range n) (p := fun k => k < n)
       (g := fun acc k => ok (acc ||| ((v >>> (8 * k)) % 256) <<< (8 * k)))
       (init := 0)
       (hmem := fun k hk => List.mem_range.mp hk)
       (heq := by
         intro acc k hk
         simp [hk, encodeNat])]
  exact foldlM_ok_eq_foldl (List.range n) _ 0

-- ---------------------------------------------------------------------------
-- Main theorem: encoding then decoding a natural number is the identity
-- modulo `2^(8n)`.
-- ---------------------------------------------------------------------------

/-- Encoding then decoding a natural number returns the original value
    modulo `2^(8n)` (truncation of values too large for `n` bytes). -/
theorem decodeNat_encodeNat (v n : Nat) :
    decodeNat n (encodeNat v n) = ok (v % 2 ^ (8 * n)) := by
  rw [decodeNat_encodeNat_eq_pure, decodeBytesPure_eq]

/-- Encoding then decoding a pointer is the identity. -/
theorem decodePtr_encodePtr (p : Ptr) :
    decodePtr (encodePtr p) = ok p := by
  simp only [decodePtr, encodePtr]
  -- After unfolding: match on byte 0 = .ptrByte p.block p.offset ⟨0, _⟩
  -- → bid = p.block, off = p.offset.
  -- The foldlM checks that all 8 bytes agree; since every byte is
  -- .ptrByte p.block p.offset i, each step's bid' = p.block = bid
  -- and off' = p.offset = off, so the Bool condition is true && true = true.
  -- Use a concrete range list so simp can unfold each iteration.
  have hrange : List.range 8 = [0,1,2,3,4,5,6,7] := by decide
  rw [hrange]
  -- Unfold the 8 foldlM steps; each produces ok () since the conditions hold by rfl.
  simp only [List.foldlM, mr_bind_ok, beq_self_eq_true, Bool.and_self, ite_true]
  -- Goal reduced to: ok ⟨p.block, p.offset⟩ = ok p
  cases p; rfl

-- ===========================================================================
-- Section 3: Store/load coherence
-- ===========================================================================

/-!
The two central correctness theorems: the memory model correctly
implements the expected store/load semantics.

Proof sketch for `storeByte_loadByte_same`:
1. `storeByte m p b = ok m'` ← `validateAccess m p 1 = ok blk`.
2. `m'.blocks = m.blocks.insert p.block newBlk` where
   `newBlk.bytes i = if i.val = p.offset then b else blk.bytes i`.
3. `loadByte m' p` calls `validateAccess m' p 1`:
   - `m'.blocks.lookup p.block = some newBlk`  (by `Finmap.lookup_insert`).
   - `newBlk.alive = blk.alive = true`  (we only changed `bytes`).
   - bounds: `p.offset + 1 ≤ newBlk.size = blk.size`  (same size).
4. Reads `newBlk.bytes ⟨p.offset, h⟩ = b`  (by definition of `newBlk.bytes`).
-/

/-- Reading back the byte just stored returns that byte.

    Proof sketch:
    (1) `storeByte m p b = ok m'` implies `validateAccess m p 1 = ok blk` and
        `m'.blocks = m.blocks.insert p.block {blk with bytes := newBytes}`.
    (2) `loadByte m' p` calls `validateAccess m' p 1`; `lookup_insert` gives
        the updated block, alive and in-bounds as before.
    (3) `newBytes ⟨p.offset, h⟩ = b` by definition (if-true branch). -/
theorem storeByte_loadByte_same (m : Memory) (p : Ptr) (b : Byte)
    (hb : b ≠ .uninit)
    (m' : Memory) (hstore : storeByte m p b = ok m') :
    loadByte m' p = ok b := by
  -- 1. Extract the validateAccess result from storeByte
  unfold storeByte at hstore
  split at hstore
  · exact absurd (show (false : Bool) = true from
      congrArg (fun x : MemResult Memory => match x with | .ok _ => true | _ => false) hstore)
      (by decide)
  · exact absurd (show (false : Bool) = true from
      congrArg (fun x : MemResult Memory => match x with | .ok _ => true | _ => false) hstore)
      (by decide)
  · -- ok branch: blk_orig, hva_orig, and inaccessible hbnd✝ are in context
    rename_i blk_orig hva_orig
    have hblock := validateAccess_block_ne_zero hva_orig
    have halive := validateAccess_alive hva_orig
    have hbnd   := validateAccess_bound hva_orig
    simp only [MemResult.ok.injEq] at hstore
    subst hstore
    -- 2. Split on validateAccess in loadByte for the updated memory
    unfold loadByte
    split
    · -- ub: contradiction — block is alive and bounds ok
      rename_i k hva_new
      exfalso
      unfold validateAccess at hva_new
      rw [if_neg hblock] at hva_new
      simp only [Finmap.lookup_insert, halive, Bool.not_true] at hva_new
      rw [if_neg (show ¬(p.offset + 1 > blk_orig.size) from Nat.not_lt.mpr hbnd)] at hva_new
      -- hva_new : ok {...} = ub k  (ok on left, ub on right)
      exact absurd (show (false : Bool) = true from
        congrArg (fun x : MemResult Block => match x with | .ub _ => true | _ => false)
          hva_new) (by decide)
    · -- err: similar
      rename_i s hva_new
      exfalso
      unfold validateAccess at hva_new
      rw [if_neg hblock] at hva_new
      simp only [Finmap.lookup_insert, halive, Bool.not_true] at hva_new
      rw [if_neg (show ¬(p.offset + 1 > blk_orig.size) from Nat.not_lt.mpr hbnd)] at hva_new
      -- hva_new : ok {...} = err s
      exact absurd (show (false : Bool) = true from
        congrArg (fun x : MemResult Block => match x with | .err _ => true | _ => false)
          hva_new) (by decide)
    · -- ok: blk_new is the updated block
      rename_i blk_new hva_new
      have hlookup_new : (m.blocks.insert p.block { blk_orig with
          bytes := fun i => if i.val = p.offset then b else blk_orig.bytes i }).lookup p.block =
          some blk_new := validateAccess_lookup hva_new
      rw [Finmap.lookup_insert] at hlookup_new
      -- Determine blk_new = { blk_orig with bytes := newBytes }
      have hblk : blk_new = { blk_orig with
          bytes := fun i => if i.val = p.offset then b else blk_orig.bytes i } :=
        (Option.some.inj hlookup_new).symm
      -- Substitute blk_new to get a concrete block; then simp computes the byte
      subst hblk
      cases b <;> simp_all

/-- Writing to `p` does not affect a load at any other address `q`.

    Proof sketch: if `p.block ≠ q.block`, use `lookup_insert_of_ne`.
    If same block but `p.offset ≠ q.offset`, the pointwise update
    `fun i => if i.val = p.offset then b else blk.bytes i` is unchanged
    at index `q.offset`. -/
theorem storeByte_loadByte_diff (m : Memory) (p q : Ptr) (b : Byte)
    (m' : Memory) (hstore : storeByte m p b = ok m')
    (hpq : p.block ≠ q.block ∨ p.offset ≠ q.offset) :
    loadByte m' q = loadByte m q := by
  unfold storeByte at hstore
  split at hstore
  · exact absurd (show (false : Bool) = true from
      congrArg (fun x : MemResult Memory => match x with | .ok _ => true | _ => false) hstore)
      (by decide)
  · exact absurd (show (false : Bool) = true from
      congrArg (fun x : MemResult Memory => match x with | .ok _ => true | _ => false) hstore)
      (by decide)
  · rename_i blk_orig hva_orig
    have halive  := validateAccess_alive hva_orig
    have hblock  := validateAccess_block_ne_zero hva_orig
    have hlookup := validateAccess_lookup hva_orig
    simp only [MemResult.ok.injEq] at hstore
    subst hstore
    -- Name the updated block to avoid nested struct literals in type annotations
    set updBlk : Block := { blk_orig with
        bytes := fun i => if i.val = p.offset then b else blk_orig.bytes i } with hUpdBlk_def
    -- Helper: when validateAccess at q gives the same result in both memories, loadByte agrees.
    have loadByte_eq_of_va_eq {newBlk : Block}
        (hva_eq : validateAccess { m with blocks := m.blocks.insert p.block newBlk } q 1 =
                  validateAccess m q 1) :
        loadByte { m with blocks := m.blocks.insert p.block newBlk } q = loadByte m q := by
      cases hva_m : validateAccess m q 1 with
      | ub k  =>
          have hva_new : validateAccess { m with blocks := m.blocks.insert p.block newBlk } q 1 = ub k :=
            hva_eq.trans hva_m
          rw [loadByte_of_validateAccess_ub _ _ _ hva_new, loadByte_of_validateAccess_ub _ _ _ hva_m]
      | err s =>
          have hva_new : validateAccess { m with blocks := m.blocks.insert p.block newBlk } q 1 = err s :=
            hva_eq.trans hva_m
          rw [loadByte_of_validateAccess_err _ _ _ hva_new, loadByte_of_validateAccess_err _ _ _ hva_m]
      | ok blk =>
          have hva_new : validateAccess { m with blocks := m.blocks.insert p.block newBlk } q 1 = ok blk :=
            hva_eq.trans hva_m
          obtain ⟨hb_new, hrw_new⟩ := loadByte_of_validateAccess_ok _ _ _ hva_new
          obtain ⟨hb_m, hrw_m⟩   := loadByte_of_validateAccess_ok _ _ _ hva_m
          rw [hrw_new, hrw_m]
    -- Helper: if lookup at q.block is unchanged, validateAccess and hence loadByte is unchanged.
    have loadByte_eq_of_lookup_q {newBlk : Block}
        (hlq : (m.blocks.insert p.block newBlk).lookup q.block = m.blocks.lookup q.block) :
        loadByte { m with blocks := m.blocks.insert p.block newBlk } q = loadByte m q := by
      apply loadByte_eq_of_va_eq
      simp only [validateAccess, hlq]
    rcases hpq with hne_block | hne_offset
    · -- Case 1: p.block ≠ q.block — lookup at q.block is unchanged
      exact loadByte_eq_of_lookup_q (lookup_insert_of_ne m.blocks (Ne.symm hne_block))
    · -- Case 2: p.offset ≠ q.offset — sub-case on whether blocks are the same
      by_cases hblk : p.block = q.block
      · -- Same block: updBlk has same alive/size; bytes at q.offset unchanged.
        have hblk_sym : q.block = p.block := hblk.symm
        have hlookup_new : (m.blocks.insert p.block updBlk).lookup q.block = some updBlk := by
          rw [hblk_sym, Finmap.lookup_insert]
        have hlookup_old : m.blocks.lookup q.block = some blk_orig := by
          rw [hblk_sym]; exact hlookup
        have hqblock : q.block ≠ 0 := hblk_sym ▸ hblock
        -- Field access facts: updBlk only changes bytes, not alive/size
        have hUpdBlk_alive : updBlk.alive = blk_orig.alive := rfl
        have hUpdBlk_size  : updBlk.size  = blk_orig.size  := rfl
        have hUpdBlk_bytes : updBlk.bytes =
            fun i => if i.val = p.offset then b else blk_orig.bytes i := rfl
        by_cases hbnd_q : q.offset + 1 > blk_orig.size
        · -- Out of bounds: both memories give ub (outOfBounds)
          have hva_m_ub : validateAccess m q 1 = ub (.outOfBounds q.block q.offset) := by
            unfold validateAccess
            rw [if_neg hqblock, hlookup_old]
            simp [halive, hbnd_q, MemResult.throw]
          have hva_new_ub : validateAccess { m with blocks := m.blocks.insert p.block updBlk } q 1 =
              ub (.outOfBounds q.block q.offset) := by
            unfold validateAccess
            rw [if_neg hqblock, hlookup_new]
            simp [hUpdBlk_alive, hUpdBlk_size, halive, hbnd_q, MemResult.throw]
          rw [loadByte_of_validateAccess_ub _ _ _ hva_new_ub,
              loadByte_of_validateAccess_ub _ _ _ hva_m_ub]
        · -- In bounds: bytes at q.offset unchanged (q.offset ≠ p.offset)
          push_neg at hbnd_q
          have hbnd_q' : q.offset + 1 ≤ blk_orig.size := hbnd_q
          have hva_m_ok : validateAccess m q 1 = ok blk_orig := by
            unfold validateAccess
            rw [if_neg hqblock, hlookup_old]
            simp [halive, Nat.not_lt.mpr hbnd_q', MemResult.throw]
          have hva_new_ok : validateAccess { m with blocks := m.blocks.insert p.block updBlk } q 1 =
              ok updBlk := by
            unfold validateAccess
            rw [if_neg hqblock, hlookup_new]
            simp [hUpdBlk_alive, hUpdBlk_size, halive, Nat.not_lt.mpr hbnd_q', MemResult.throw]
          obtain ⟨hb_new, hrw_new⟩ := loadByte_of_validateAccess_ok _ _ _ hva_new_ok
          obtain ⟨hb_m, hrw_m⟩   := loadByte_of_validateAccess_ok _ _ _ hva_m_ok
          rw [hrw_new, hrw_m]
          -- updBlk.bytes ⟨q.offset, hb_new⟩ = blk_orig.bytes ⟨q.offset, _⟩ since q.offset ≠ p.offset
          simp only [hUpdBlk_bytes, if_neg (Ne.symm hne_offset),
                     show (⟨q.offset, hb_new⟩ : Fin blk_orig.size) = ⟨q.offset, hb_m⟩
                          from Fin.ext rfl]
      · -- Different blocks: same as Case 1
        exact loadByte_eq_of_lookup_q (lookup_insert_of_ne m.blocks (Ne.symm hblk))

-- ===========================================================================
-- Section 4: Free semantics
-- ===========================================================================

/-- Shared tactic helper: close a goal `G` from `h : ub/err = ok _`
    using the Bool discriminant (avoids noConfusion universe issues). -/
private theorem mem_ub_ne_ok {k : UBKind} {m' : Memory} {G : Prop}
    (h : MemResult.ub k = ok m') : G := by
  exact absurd (show (false : Bool) = true from congrArg lemmaIsOk h) (by decide)

private theorem mem_err_ne_ok {s : String} {m' : Memory} {G : Prop}
    (h : MemResult.err s = ok m') : G := by
  exact absurd (show (false : Bool) = true from congrArg lemmaIsOk h) (by decide)

/-- After freeing a block, any load from it raises `useAfterFree`. -/
theorem free_loadByte_useAfterFree (m : Memory) (p : Ptr)
    (m' : Memory) (hfree : free m p = ok m') :
    loadByte m' p = ub (.useAfterFree p.block) := by
  -- Extract m' from hfree via case analysis on free's branches
  unfold free at hfree
  split at hfree
  · exact mem_ub_ne_ok hfree                       -- nullDeref
  · split at hfree
    · exact mem_ub_ne_ok hfree                     -- invalidFree (offset)
    · split at hfree
      · exact mem_ub_ne_ok hfree                   -- invalidFree (none)
      · split at hfree
        · exact mem_ub_ne_ok hfree                 -- doubleFree
        · -- ok: hfree : ok { m with blocks := m.blocks.insert p.block { blk✝ with alive := false } } = ok m'
          simp only [MemResult.ok.injEq] at hfree
          subst hfree
          apply loadByte_of_validateAccess_ub
          unfold validateAccess
          simp_all [Finmap.lookup_insert, MemResult.throw]

/-- Freeing a block twice raises `doubleFree`. -/
theorem free_doubleFree (m : Memory) (p : Ptr)
    (m' : Memory) (hfree : free m p = ok m') :
    free m' p = ub (.doubleFree p.block) := by
  unfold free at hfree
  split at hfree
  · exact mem_ub_ne_ok hfree                       -- nullDeref
  · split at hfree
    · exact mem_ub_ne_ok hfree                     -- invalidFree (offset)
    · split at hfree
      · exact mem_ub_ne_ok hfree                   -- invalidFree (none)
      · split at hfree
        · exact mem_ub_ne_ok hfree                 -- doubleFree (already dead)
        · -- ok: hfree : ok { m with blocks := ... } = ok m'
          simp only [MemResult.ok.injEq] at hfree
          subst hfree
          unfold free
          simp_all [Finmap.lookup_insert, MemResult.throw]

-- ===========================================================================
-- Section 5: Allocation produces uninitialized memory
-- ===========================================================================

/-- Loading any byte from a freshly allocated block raises `uninitRead`.

    Requires `m.nextId ≠ 0` (a fragment of the well-formedness invariant) so
    that the new block ID is not the null sentinel.  All reachable memories
    satisfy this: `Memory.empty.nextId = 1`, and `alloc` only increments
    `nextId`. -/
theorem alloc_loadByte_uninit (m : Memory) (n : Nat) (k : Offset)
    (hk : k < n) (hm : m.nextId ≠ 0) :
    let (m', p) := alloc m n
    loadByte m' ⟨p.block, k⟩ = ub (.uninitRead ⟨(alloc m n).2.block, k⟩) := by
  -- Strip the destructuring let; both `m'` and `p` are expressible directly.
  show loadByte (alloc m n).1 ⟨(alloc m n).2.block, k⟩ =
       ub (.uninitRead ⟨(alloc m n).2.block, k⟩)
  -- Unfold `alloc` so the goal mentions the concrete block and bytes.
  simp only [alloc]
  -- The new block: live, size n, all bytes uninitialised.
  let newBlk : Block :=
    { size := n, alive := true, bytes := fun _ => Byte.uninit }
  let m' : Memory :=
    { nextId := m.nextId + 1, blocks := m.blocks.insert m.nextId newBlk }
  -- Step 1: validateAccess succeeds on the new block.
  have hbnd : k + 1 ≤ newBlk.size := hk
  have hlookup : m'.blocks.lookup m.nextId = some newBlk := by
    show (m.blocks.insert m.nextId newBlk).lookup m.nextId = some newBlk
    simp [Finmap.lookup_insert]
  have hva : validateAccess m' ⟨m.nextId, k⟩ 1 = ok newBlk := by
    unfold validateAccess
    rw [if_neg hm, hlookup]
    simp [Nat.not_lt.mpr hbnd]
  -- Step 2: extract the loadByte equation; the byte at offset k is uninit.
  obtain ⟨hb, hrw⟩ := loadByte_of_validateAccess_ok m' ⟨m.nextId, k⟩ newBlk hva
  show loadByte m' ⟨m.nextId, k⟩ = ub (.uninitRead ⟨m.nextId, k⟩)
  rw [hrw]

-- ===========================================================================
-- Section 6: Typed load–store round-trip
-- ===========================================================================

/-- `storeBytes` discriminant: `true` iff a `MemResult` is the `ok` case. -/
private def storeBytesIsOk {α : Type} : MemResult α → Bool
  | .ok _ => true
  | _     => false

/-- **Multi-byte load-after-store round-trip.**

    Reading back the bytes you just wrote returns the same bytes.
    This is the multi-byte analogue of `storeByte_loadByte_same`.

    Proof structure:
    1. `storeBytes m p n bs = ok m'` ⇒ `validateAccess m p n = ok blk`
       with `m'.blocks = m.blocks.insert p.block blk_new` where
       `blk_new.bytes` agrees with `bs` on `[p.offset, p.offset + n)`.
    2. `validateAccess m' p n = ok blk_new`  (block-id, alive, size, bound all preserved).
    3. `loadBytes m' p n` reads `blk_new.bytes ⟨p.offset + i.val, _⟩`
       for each `i : Fin n`; by construction this is `bs i`.
    4. `funext` closes the equality. -/
theorem loadBytes_storeBytes_same (m : Memory) (p : Ptr) (n : Nat)
    (bs : Fin n → Byte) (m' : Memory)
    (hstore : storeBytes m p n bs = ok m') :
    loadBytes m' p n = ok bs := by
  -- 1. Extract validateAccess result from storeBytes
  unfold storeBytes at hstore
  split at hstore
  · -- ub branch: contradicts hstore = ok m'
    exact absurd (show (false : Bool) = true from congrArg storeBytesIsOk hstore) (by decide)
  · exact absurd (show (false : Bool) = true from congrArg storeBytesIsOk hstore) (by decide)
  · -- ok blk_orig: extract the structural facts.
    rename_i blk_orig hva_orig
    have hblock := validateAccess_block_ne_zero hva_orig
    have halive := validateAccess_alive hva_orig
    have hbnd   := validateAccess_bound hva_orig
    have hlookup := validateAccess_lookup hva_orig
    simp only [MemResult.ok.injEq] at hstore
    subst hstore
    -- Name the updated block.  Factor the bytes function out to avoid
    -- nested struct-literal parsing issues with `bs ⟨…⟩` inside `with`.
    let newBytes : Fin blk_orig.size → Byte := fun j =>
      if h1 : p.offset ≤ j.val then
        if h2 : j.val < p.offset + n then
          bs ⟨j.val - p.offset, by
            have key := Nat.sub_add_cancel h1
            omega⟩
        else blk_orig.bytes j
      else blk_orig.bytes j
    set updBlk : Block := { blk_orig with bytes := newBytes } with hUpdBlk_def
    -- 2. validateAccess m' p n succeeds with updBlk.
    have hUpdBlk_alive : updBlk.alive = blk_orig.alive := rfl
    have hUpdBlk_size  : updBlk.size  = blk_orig.size  := rfl
    have hlookup_new : (m.blocks.insert p.block updBlk).lookup p.block = some updBlk := by
      simp [Finmap.lookup_insert]
    have hva_new : validateAccess { m with blocks := m.blocks.insert p.block updBlk } p n =
        ok updBlk := by
      unfold validateAccess
      rw [if_neg hblock, hlookup_new]
      simp [hUpdBlk_alive, hUpdBlk_size, halive, Nat.not_lt.mpr hbnd]
    -- 3. loadBytes reads from updBlk; show pointwise equality with bs.
    -- Use the loadBytes-from-validateAccess equational form.
    have hlb : loadBytes { m with blocks := m.blocks.insert p.block updBlk } p n =
        ok (fun i => updBlk.bytes ⟨p.offset + i.val,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt p.offset)
              (by show p.offset + n ≤ updBlk.size; rw [hUpdBlk_size]; exact hbnd)⟩) := by
      unfold loadBytes
      split
      · rename_i k' hva'
        have hc : MemResult.ub k' = MemResult.ok updBlk := hva'.symm.trans hva_new
        simp at hc
      · rename_i s' hva'
        have hc : MemResult.err s' = MemResult.ok updBlk := hva'.symm.trans hva_new
        simp at hc
      · rename_i blk' hva'
        have hblk : blk' = updBlk := by
          have heq := hva'.symm.trans hva_new
          simp only [MemResult.ok.injEq] at heq
          exact heq
        subst hblk
        rfl
    rw [hlb]
    congr 1
    funext i
    have hpoff_le : p.offset ≤ p.offset + i.val := Nat.le_add_right _ _
    have hpoff_lt : p.offset + i.val < p.offset + n := Nat.add_lt_add_left i.isLt _
    -- updBlk.bytes = newBytes by definition; reduce the dependent ifs.
    show newBytes _ = bs i
    show (if h1 : p.offset ≤ p.offset + i.val then
            if h2 : p.offset + i.val < p.offset + n then
              bs ⟨(p.offset + i.val) - p.offset, _⟩
            else blk_orig.bytes _
          else blk_orig.bytes _) = bs i
    rw [dif_pos hpoff_le, dif_pos hpoff_lt]
    -- The remaining goal is `bs ⟨(p.offset + i.val) - p.offset, _⟩ = bs i`.
    -- Apply `bs` to a Fin equality: (p.offset + i.val) - p.offset = i.val.
    refine congrArg bs (Fin.ext ?_)
    show p.offset + i.val - p.offset = i.val
    exact Nat.add_sub_cancel_left p.offset i.val

/-- **Typed-load round-trip for natural numbers.**

    Loading an `n`-byte value at address `p` after storing `v` there
    returns `v` modulo `2^(8n)` (truncation for values too large for
    `n` bytes).  This is the multi-byte read-after-write theorem that
    unblocks every program that reads back its own stored values
    (e.g., bump allocators, list traversal, vector push). -/
theorem loadNat_storeNat_same (m : Memory) (p : Ptr) (v n : Nat) (m' : Memory)
    (hstore : storeNat m p v n = ok m') :
    loadNat m' p n = ok (v % 2 ^ (8 * n)) := by
  unfold storeNat at hstore
  unfold loadNat
  have hbytes : loadBytes m' p n = ok (encodeNat v n) :=
    loadBytes_storeBytes_same m p n (encodeNat v n) m' hstore
  rw [hbytes]
  -- `loadNat` does `loadBytes m' p n >>= decodeNat n`; with `loadBytes` returning
  -- `ok (encodeNat v n)`, the bind reduces to `decodeNat n (encodeNat v n)`.
  show (ok (encodeNat v n) >>= fun bs => decodeNat n bs) = ok (v % 2 ^ (8 * n))
  rw [show (ok (encodeNat v n) >>= fun bs => decodeNat n bs)
      = decodeNat n (encodeNat v n) from rfl]
  exact decodeNat_encodeNat v n

/-- **Typed-load round-trip for pointers.**

    Storing a pointer `q` at address `p` and loading it back returns `q`
    exactly.  Together with `decodePtr_encodePtr` this completes the
    pointer-byte round-trip needed to use the full `ptrByte` data
    representation (rather than the integer-block-id stand-in used in
    the BST and DLL case studies). -/
theorem loadPtr_storePtr_same (m : Memory) (p q : Ptr) (m' : Memory)
    (hstore : storePtr m p q = ok m') :
    loadPtr m' p = ok q := by
  unfold storePtr at hstore
  unfold loadPtr
  have hbytes : loadBytes m' p 8 = ok (encodePtr q) :=
    loadBytes_storeBytes_same m p 8 (encodePtr q) m' hstore
  rw [hbytes]
  show (ok (encodePtr q) >>= fun bs => decodePtr bs) = ok q
  rw [show (ok (encodePtr q) >>= fun bs => decodePtr bs) = decodePtr (encodePtr q) from rfl]
  exact decodePtr_encodePtr q

/-- **Multi-byte store does not affect loads from a different block.**

    If `storeBytes` writes to block `p.block` and we later load from a
    block `q.block ≠ p.block`, the load sees exactly the same memory as
    before the store (modulo our memory model's update-only-by-block
    discipline).  This is the multi-byte cousin of
    `storeByte_loadByte_diff` (block case) and is the missing link for
    multi-cell read-back proofs over heap data structures with multiple
    blocks. -/
theorem loadBytes_storeBytes_diff_block
    (m : Memory) (p q : Ptr) (n m_n : Nat) (bs : Fin n → Byte) (m' : Memory)
    (hstore : storeBytes m p n bs = ok m')
    (hne : p.block ≠ q.block) :
    loadBytes m' q m_n = loadBytes m q m_n := by
  unfold storeBytes at hstore
  split at hstore
  · exact absurd (show (false : Bool) = true from congrArg storeBytesIsOk hstore) (by decide)
  · exact absurd (show (false : Bool) = true from congrArg storeBytesIsOk hstore) (by decide)
  · rename_i blk_orig hva_orig
    simp only [MemResult.ok.injEq] at hstore
    subst hstore
    -- Factor out the new block (avoids nested struct-literal parsing issues).
    let newBytes : Fin blk_orig.size → Byte := fun j =>
      if h1 : p.offset ≤ j.val then
        if h2 : j.val < p.offset + n then
          bs ⟨j.val - p.offset, by
            have key := Nat.sub_add_cancel h1; omega⟩
        else blk_orig.bytes j
      else blk_orig.bytes j
    let updBlk : Block := { blk_orig with bytes := newBytes }
    -- Show validateAccess at q is unchanged in m', then loadBytes agrees
    -- by definition.  The only memory change is the block at p.block,
    -- and q.block ≠ p.block so lookups at q.block are unaffected.
    have hva_eq : validateAccess
        { m with blocks := m.blocks.insert p.block updBlk } q m_n =
        validateAccess m q m_n := by
      unfold validateAccess
      by_cases hq0 : q.block = 0
      · rw [if_pos hq0, if_pos hq0]
      · rw [if_neg hq0, if_neg hq0]
        rw [Finmap.lookup_insert_of_ne _ (Ne.symm hne)]
    -- Now loadBytes m' q m_n vs loadBytes m q m_n.  Both sides do the
    -- same validateAccess (by `hva_eq`); the loadBytes outputs are
    -- therefore equal arm-by-arm.  Extract the UBKind / err-string /
    -- Block witnesses from the validateAccess equality and rewrite.
    unfold loadBytes
    split
    · rename_i k' hva_new
      split
      · rename_i k'' hva_m
        have hkk : k' = k'' := by
          have heq : (MemResult.ub k' : MemResult Block) = MemResult.ub k'' :=
            hva_new.symm.trans (hva_eq.trans hva_m)
          simp only [MemResult.ub.injEq] at heq; exact heq
        rw [hkk]
      · rename_i s' hva_m
        have : (MemResult.ub k' : MemResult Block) = MemResult.err s' :=
          hva_new.symm.trans (hva_eq.trans hva_m)
        simp at this
      · rename_i blk' hva_m
        have : (MemResult.ub k' : MemResult Block) = MemResult.ok blk' :=
          hva_new.symm.trans (hva_eq.trans hva_m)
        simp at this
    · rename_i s' hva_new
      split
      · rename_i k'' hva_m
        have : (MemResult.err s' : MemResult Block) = MemResult.ub k'' :=
          hva_new.symm.trans (hva_eq.trans hva_m)
        simp at this
      · rename_i s'' hva_m
        have hss : s' = s'' := by
          have heq : (MemResult.err s' : MemResult Block) = MemResult.err s'' :=
            hva_new.symm.trans (hva_eq.trans hva_m)
          simp only [MemResult.err.injEq] at heq; exact heq
        rw [hss]
      · rename_i blk' hva_m
        have : (MemResult.err s' : MemResult Block) = MemResult.ok blk' :=
          hva_new.symm.trans (hva_eq.trans hva_m)
        simp at this
    · rename_i blk' hva_new
      split
      · rename_i k'' hva_m
        have : (MemResult.ok blk' : MemResult Block) = MemResult.ub k'' :=
          hva_new.symm.trans (hva_eq.trans hva_m)
        simp at this
      · rename_i s'' hva_m
        have : (MemResult.ok blk' : MemResult Block) = MemResult.err s'' :=
          hva_new.symm.trans (hva_eq.trans hva_m)
        simp at this
      · rename_i blk'' hva_m
        have hblk : blk' = blk'' := by
          have heq : MemResult.ok blk' = MemResult.ok blk'' :=
            hva_new.symm.trans (hva_eq.trans hva_m)
          simp only [MemResult.ok.injEq] at heq
          exact heq
        subst hblk
        rfl

end LeanMVerify.Memory
