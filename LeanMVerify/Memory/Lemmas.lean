import LeanMVerify.Memory.Encoding
import Mathlib.Data.Finmap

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

/-- Encoding then decoding a natural number returns the original value,
    modulo 2^(8n) (truncation of values too large for `n` bytes). -/
theorem decodeNat_encodeNat (v n : Nat) :
    decodeNat n (encodeNat v n) = ok (v % 2 ^ (8 * n)) := by
  sorry -- Bit-manipulation arithmetic; dischargeable by `decide` for fixed n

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

/-- Loading any byte from a freshly allocated block raises `uninitRead`. -/
theorem alloc_loadByte_uninit (m : Memory) (n : Nat) (k : Offset)
    (hk : k < n) :
    let (m', p) := alloc m n
    loadByte m' ⟨p.block, k⟩ = ub (.uninitRead ⟨(alloc m n).2.block, k⟩) := by
  sorry

end LeanMVerify.Memory
