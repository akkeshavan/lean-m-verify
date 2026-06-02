import LeanMVerify.Memory.Basic
import Mathlib.Data.Finmap

/-!
# Memory Operations

Defines the `Memory` state and all primitive byte-level operations.

## Memory Representation

`Memory` is a pair:
- `nextId : Nat` — monotone counter; all block IDs in use are `< nextId`.
- `blocks : Finmap (fun _ : BlockId => Block)` — partial map of all blocks,
  including dead ones (retained for use-after-free detection).

## Operations

| Operation               | Returns       | UB conditions                            |
|-------------------------|---------------|------------------------------------------|
| `alloc n`               | `Memory × Ptr`| (none; always succeeds)                  |
| `free p`                | `MemResult`   | null, interior pointer, double-free      |
| `loadByte p`            | `MemResult`   | OOB, UAF, uninit                         |
| `storeByte p b`         | `MemResult`   | OOB, UAF                                 |
| `loadBytes p n`         | `MemResult`   | OOB, UAF                                 |
| `storeBytes p n bs`     | `MemResult`   | OOB, UAF                                 |
-/

namespace LeanMVerify.Memory

open MemResult

-- ---------------------------------------------------------------------------
-- Memory state
-- ---------------------------------------------------------------------------

/-- The complete memory state.

    Well-formedness invariant (maintained by all operations, not enforced
    by the type):
    - `blocks.lookup 0 = none`  (block 0 is the null sentinel, never allocated)
    - For all `b`, if `blocks.lookup b = some _` then `b < nextId`.

    This invariant is established by the theorems in `Lemmas.lean`. -/
structure Memory where
  nextId : Nat
  blocks : Finmap (fun _ : BlockId => Block)
  deriving Inhabited

/-- The initial empty memory. `nextId` starts at 1, reserving 0 for null. -/
def Memory.empty : Memory := { nextId := 1, blocks := ∅ }

-- ---------------------------------------------------------------------------
-- Allocation
-- ---------------------------------------------------------------------------

/-- Allocate a fresh block of `n` **uninitialized** bytes.
    Returns the updated memory and a base pointer to the new block.

    The new `BlockId` is `m.nextId`, which is guaranteed fresh by the
    well-formedness invariant: no existing pointer can alias the new block. -/
def alloc (m : Memory) (n : Nat) : Memory × Ptr :=
  let bid := m.nextId
  let blk : Block := { size := n, alive := true, bytes := fun _ => .uninit }
  let m'  : Memory := {
    nextId := bid + 1,
    blocks := m.blocks.insert bid blk }
  (m', ⟨bid, 0⟩)

-- ---------------------------------------------------------------------------
-- Deallocation
-- ---------------------------------------------------------------------------

/-- Free the block pointed to by `p`.

    **Preconditions** (violation → UB):
    - `p.block ≠ 0`  (not a null dereference)
    - `p.offset = 0` (must be a base pointer, not an interior pointer)
    - the block must exist and be live (`alive = true`)

    **Postcondition**: the block remains in the map with `alive = false`,
    so subsequent accesses can be detected as use-after-free rather than
    silently aliasing a future allocation. -/
def free (m : Memory) (p : Ptr) : MemResult Memory :=
  if p.block = 0 then throw .nullDeref
  else if p.offset ≠ 0 then throw (.invalidFree p)
  else match m.blocks.lookup p.block with
    | none     => throw (.invalidFree p)
    | some blk =>
      if !blk.alive then throw (.doubleFree p.block)
      else ok { m with blocks :=
        m.blocks.insert p.block { blk with alive := false } }

-- ---------------------------------------------------------------------------
-- Access validation
-- ---------------------------------------------------------------------------

/-- Validate a `sz`-byte access at pointer `p`.

    Performs four checks, in order:
    1. `p.block ≠ 0`  (non-null)
    2. The block `p.block` exists in the memory map.
    3. The block is live.
    4. The range `[p.offset, p.offset + sz)` lies within the block.

    Returns the block on success; a named UB on any violation. -/
def validateAccess (m : Memory) (p : Ptr) (sz : Nat) : MemResult Block :=
  if p.block = 0 then throw .nullDeref
  else match m.blocks.lookup p.block with
    | none     => throw (.outOfBounds p.block p.offset)
    | some blk =>
      if !blk.alive              then throw (.useAfterFree p.block)
      else if p.offset + sz > blk.size then throw (.outOfBounds p.block p.offset)
      else ok blk

-- ---------------------------------------------------------------------------
-- Bound lemma for validateAccess
-- ---------------------------------------------------------------------------

/-- Discriminant: `true` iff a `MemResult` is the `ok` case. Used to prove
    constructor-distinctness without relying on `noConfusion` (which has
    universe issues in Lean 4.30 for `MemResult Block`). -/
private def memResultOk {α : Type} : MemResult α → Bool
  | .ok _ => true
  | _     => false

/-- When `validateAccess m p sz` succeeds with `blk`, the range fits: `p.offset + sz ≤ blk.size`. -/
theorem validateAccess_bound {m : Memory} {p : Ptr} {sz : Nat} {blk : Block}
    (h : validateAccess m p sz = .ok blk) : p.offset + sz ≤ blk.size := by
  unfold validateAccess at h
  -- Split all the ifs/matches. For each contradiction branch (ub = ok), we derive
  -- `(false : Bool) = true` via the discriminant and dispatch by `decide` on the
  -- closed proposition `¬(false = true)`.
  split at h
  · -- nullDeref: h : ub ... = ok blk
    have hbool : (false : Bool) = true := congrArg memResultOk h
    exact absurd hbool (by decide)
  · split at h
    · -- outOfBounds (no block): h : ub ... = ok blk
      have hbool : (false : Bool) = true := congrArg memResultOk h
      exact absurd hbool (by decide)
    · split at h
      · -- useAfterFree: h : ub ... = ok blk
        have hbool : (false : Bool) = true := congrArg memResultOk h
        exact absurd hbool (by decide)
      · split at h
        · -- outOfBounds (sz): h : ub ... = ok blk
          have hbool : (false : Bool) = true := congrArg memResultOk h
          exact absurd hbool (by decide)
        · -- ok branch: h : ok blk✝ = ok blk
          -- Context also has inaccessible ¬(p.offset + sz > blk✝.size) from the split.
          simp only [MemResult.ok.injEq] at h
          -- h : blk✝ = blk; goal: p.offset + sz ≤ blk.size
          rw [← h]
          -- goal now: p.offset + sz ≤ blk✝.size
          -- Convert the inaccessible ¬(a > b) hypotheses to a ≤ b, then close.
          simp only [gt_iff_lt, not_lt] at *
          assumption

-- ---------------------------------------------------------------------------
-- Additional validateAccess consequence lemmas
-- ---------------------------------------------------------------------------

/-- When `validateAccess` succeeds, the block ID is non-null. -/
theorem validateAccess_block_ne_zero {m : Memory} {p : Ptr} {sz : Nat} {blk : Block}
    (h : validateAccess m p sz = ok blk) : p.block ≠ 0 := by
  unfold validateAccess at h
  split at h
  · exact absurd (show (false : Bool) = true from congrArg memResultOk h) (by decide)
  · omega

/-- When `validateAccess` succeeds, the block exists in the memory map at `p.block`. -/
theorem validateAccess_lookup {m : Memory} {p : Ptr} {sz : Nat} {blk : Block}
    (h : validateAccess m p sz = ok blk) : m.blocks.lookup p.block = some blk := by
  unfold validateAccess at h
  split at h
  · exact absurd (show (false : Bool) = true from congrArg memResultOk h) (by decide)
  · split at h
    · exact absurd (show (false : Bool) = true from congrArg memResultOk h) (by decide)
    · split at h
      · exact absurd (show (false : Bool) = true from congrArg memResultOk h) (by decide)
      · split at h
        · exact absurd (show (false : Bool) = true from congrArg memResultOk h) (by decide)
        · simp only [MemResult.ok.injEq] at h
          subst h
          assumption  -- inaccessible hlookup : m.blocks.lookup p.block = some blk✝

/-- When `validateAccess` succeeds, the block is alive. -/
theorem validateAccess_alive {m : Memory} {p : Ptr} {sz : Nat} {blk : Block}
    (h : validateAccess m p sz = ok blk) : blk.alive = true := by
  unfold validateAccess at h
  split at h
  · exact absurd (show (false : Bool) = true from congrArg memResultOk h) (by decide)
  · split at h
    · exact absurd (show (false : Bool) = true from congrArg memResultOk h) (by decide)
    · split at h
      · exact absurd (show (false : Bool) = true from congrArg memResultOk h) (by decide)
      · split at h
        · exact absurd (show (false : Bool) = true from congrArg memResultOk h) (by decide)
        · simp only [MemResult.ok.injEq] at h
          subst h
          -- inaccessible: !blk✝.alive = false (from isFalse branch); derive blk✝.alive = true
          simp_all [Bool.not_eq_true]

-- ---------------------------------------------------------------------------
-- Byte-level load
-- ---------------------------------------------------------------------------

/-- Read one byte at `p`.

    Returns UB if the byte is uninitialized (`uninitRead`).
    Pointer bytes (`ptrByte`) are returned as-is; the caller uses
    `decodePtr` to reconstruct a typed pointer value from 8 such bytes. -/
def loadByte (m : Memory) (p : Ptr) : MemResult Byte :=
  match hva : validateAccess m p 1 with
  | ub k  => ub k
  | err s => err s
  | ok blk =>
    have h : p.offset < blk.size := Nat.lt_of_succ_le (validateAccess_bound hva)
    match blk.bytes ⟨p.offset, h⟩ with
    | .uninit => ub (.uninitRead p)
    | byte    => ok byte

/-- `loadByte` propagates `validateAccess` UB results directly.
    Exposed so `Lemmas.lean` can reason about loads on freed/modified memory. -/
theorem loadByte_of_validateAccess_ub (m : Memory) (p : Ptr) (k : UBKind)
    (h : validateAccess m p 1 = ub k) : loadByte m p = ub k := by
  unfold loadByte
  -- split on the match hva : validateAccess m p 1 inside loadByte
  split
  · -- ub k' branch: extract k' = k from the Block-typed equation, then subst
    rename_i k' hva'
    have heq : (ub k' : MemResult Block) = ub k := hva'.symm.trans h
    simp only [MemResult.ub.injEq] at heq
    subst heq; rfl
  · -- err branch: contradiction (err ≠ ub)
    rename_i _ hva'
    have : (false : Bool) = true :=
      congrArg (fun x : MemResult Block => match x with | .ub _ => true | _ => false)
               (hva'.symm.trans h)
    exact absurd this (by decide)
  · -- ok branch: contradiction (ok ≠ ub)
    rename_i _ hva'
    have : (false : Bool) = true :=
      congrArg (fun x : MemResult Block => match x with | .ub _ => true | _ => false)
               (hva'.symm.trans h)
    exact absurd this (by decide)

/-- `loadByte` propagates `validateAccess` err results directly. -/
theorem loadByte_of_validateAccess_err (m : Memory) (p : Ptr) (s : String)
    (h : validateAccess m p 1 = err s) : loadByte m p = err s := by
  unfold loadByte
  split
  · rename_i k' hva'
    have : (false : Bool) = true :=
      congrArg (fun x : MemResult Block => match x with | .err _ => true | _ => false)
               (hva'.symm.trans h)
    exact absurd this (by decide)
  · rename_i s' hva'
    have heq : (err s' : MemResult Block) = err s := hva'.symm.trans h
    simp only [MemResult.err.injEq] at heq
    subst heq; rfl
  · rename_i _ hva'
    have : (false : Bool) = true :=
      congrArg (fun x : MemResult Block => match x with | .err _ => true | _ => false)
               (hva'.symm.trans h)
    exact absurd this (by decide)

/-- When `validateAccess m p 1 = ok blk`, `loadByte m p` reads `blk.bytes` at `p.offset`.
    Returns `∃ hb, loadByte m p = match blk.bytes ⟨p.offset, hb⟩ with ...`
    so callers can `obtain ⟨hb, hrw⟩` and rewrite.
    The `∃` avoids pinning a specific proof term in the statement, sidestepping
    definitional proof-irrelevance issues in Lean 4. -/
theorem loadByte_of_validateAccess_ok (m : Memory) (p : Ptr) (blk : Block)
    (h : validateAccess m p 1 = ok blk) :
    ∃ (hb : p.offset < blk.size),
    loadByte m p =
      match blk.bytes ⟨p.offset, hb⟩ with
      | .uninit => ub (.uninitRead p)
      | byte    => ok byte := by
  unfold loadByte
  split
  · rename_i k' hva'
    exact absurd (show (false : Bool) = true from
      congrArg (fun x : MemResult Block => match x with | .ub _ => true | _ => false)
               (h.symm.trans hva')) (by decide)
  · rename_i _ hva'
    exact absurd (show (false : Bool) = true from
      congrArg (fun x : MemResult Block => match x with | .err _ => true | _ => false)
               (h.symm.trans hva')) (by decide)
  · rename_i blk' hva'
    have hblk : blk' = blk := by
      have heq := hva'.symm.trans h; simp only [MemResult.ok.injEq] at heq; exact heq
    subst hblk
    -- With `loadByte`'s ok arm now using `| byte => ok byte` (match variable),
    -- providing `hva'` as the witness makes both sides definitionally equal by rfl.
    exact ⟨Nat.lt_of_succ_le (validateAccess_bound hva'), rfl⟩

-- ---------------------------------------------------------------------------
-- Byte-level store
-- ---------------------------------------------------------------------------

/-- Write byte `b` at `p`.

    The block's byte function is updated pointwise: only the byte at
    `p.offset` changes; all other bytes are preserved by the closure
    `fun i => if i.val = p.offset then b else blk.bytes i`. -/
def storeByte (m : Memory) (p : Ptr) (b : Byte) : MemResult Memory :=
  match hva : validateAccess m p 1 with
  | ub k  => ub k
  | err s => err s
  | ok blk =>
    have h : p.offset < blk.size := by
      exact Nat.lt_of_succ_le (validateAccess_bound hva)
    let newBytes : Fin blk.size → Byte :=
      fun i => if i.val = p.offset then b else blk.bytes i
    ok { m with blocks :=
      m.blocks.insert p.block { blk with bytes := newBytes } }

-- ---------------------------------------------------------------------------
-- Multi-byte load
-- ---------------------------------------------------------------------------

/-- Read `n` consecutive bytes starting at `p`.

    After bounds and liveness validation, returns the bytes as a function
    `Fin n → Byte` (a slice of the block's byte array).  Uninitialized bytes
    are **not** checked here; callers use `decodeNat` / `decodePtr` which
    propagate `uninitRead` when they encounter them. -/
def loadBytes (m : Memory) (p : Ptr) (n : Nat) : MemResult (Fin n → Byte) :=
  match hva : validateAccess m p n with
  | ub k  => ub k
  | err s => err s
  | ok blk =>
    have hbnd : p.offset + n ≤ blk.size := validateAccess_bound hva
    ok fun i => blk.bytes ⟨p.offset + i.val,
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt p.offset) hbnd⟩

-- ---------------------------------------------------------------------------
-- Multi-byte store
-- ---------------------------------------------------------------------------

/-- Write `n` bytes (given as `Fin n → Byte`) starting at `p`.

    Bytes in `[p.offset, p.offset + n)` are replaced by `bs`; bytes
    outside that range are unchanged. -/
def storeBytes (m : Memory) (p : Ptr) (n : Nat) (bs : Fin n → Byte) :
    MemResult Memory :=
  match hva : validateAccess m p n with
  | ub k  => ub k
  | err s => err s
  | ok blk =>
    have hbnd : p.offset + n ≤ blk.size := validateAccess_bound hva
    let newBytes : Fin blk.size → Byte := fun j =>
      if h1 : p.offset ≤ j.val then
        if h2 : j.val < p.offset + n then
          bs ⟨j.val - p.offset, by
            -- Give omega the cancellation fact so it can reason about Nat monus.
            have key := Nat.sub_add_cancel h1  -- (j.val - p.offset) + p.offset = j.val
            omega⟩
        else blk.bytes j
      else blk.bytes j
    ok { m with blocks :=
      m.blocks.insert p.block { blk with bytes := newBytes } }

end LeanMVerify.Memory
