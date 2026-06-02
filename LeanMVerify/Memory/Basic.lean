import Mathlib.Data.Finmap

/-!
# Memory Model: Core Types

We formalize a CompCert-style concrete memory model for verifying
unsafe Rust and C programs in Lean 4.

Key design decisions:
- Pointers carry **provenance** (a `BlockId`) preventing integer forgery.
- Memory bytes are typed: `uninit | concrete | ptrByte`, making UB explicit.
- `MemResult` is a three-outcome monad: `ok`, `ub`, `err`.

Reference: Leroy & Blazy, "Formal Verification of a C-like Memory Model
and Its Uses for Verifying Program Transformations", JAR 2008.
-/

namespace LeanMVerify.Memory

-- ---------------------------------------------------------------------------
-- Address types
-- ---------------------------------------------------------------------------

/-- A block identifier. Each call to `alloc` produces a globally fresh one.
    Block 0 is reserved as the "null" sentinel and is never allocated. -/
abbrev BlockId := Nat

/-- A byte offset within a block. -/
abbrev Offset := Nat

/-- A pointer value with explicit **provenance**.

    `Ptr.block` names the allocated block this pointer originates from.
    `Ptr.offset` is the byte displacement within that block.

    Provenance is the critical invariant: you cannot manufacture a valid
    pointer to block `b` from an arbitrary integer. All valid pointers
    descend from the base pointer returned by `alloc`. -/
structure Ptr where
  block  : BlockId
  offset : Offset
  deriving DecidableEq, Repr, Inhabited

/-- The null pointer. Dereferencing it is always undefined behavior. -/
def Ptr.null : Ptr := ⟨0, 0⟩

/-- Pointer arithmetic: add a signed offset. The result may be out-of-bounds;
    that is checked lazily at the point of access. -/
def Ptr.add (p : Ptr) (n : Int) : Ptr :=
  { p with offset := (p.offset + n).toNat }

-- ---------------------------------------------------------------------------
-- Memory bytes
-- ---------------------------------------------------------------------------

/-- A single byte in memory, in one of three states:

    - `uninit`: uninitialized. Reading is undefined behavior.
    - `concrete b`: a concrete 8-bit value.
    - `ptrByte bid off i`: the `i`-th (of 8) bytes of a pointer to
      `(bid, off)`. Storing pointer provenance at byte granularity allows
      pointer values to survive arbitrary store/load round-trips through
      memory, so `loadPtr ∘ storePtr = id` holds exactly. -/
inductive Byte where
  | uninit   : Byte
  | concrete : Fin 256 → Byte
  | ptrByte  : BlockId → Offset → Fin 8 → Byte
  deriving DecidableEq, Repr, Inhabited

-- ---------------------------------------------------------------------------
-- Blocks
-- ---------------------------------------------------------------------------

/-- A contiguous memory block of `size` bytes.

    Freed blocks remain in the memory map with `alive = false` so that
    use-after-free accesses can be detected rather than silently aliasing
    fresh allocations (the "tombstone" discipline). -/
structure Block where
  size  : Nat
  alive : Bool
  bytes : Fin size → Byte

-- ---------------------------------------------------------------------------
-- Undefined Behavior taxonomy
-- ---------------------------------------------------------------------------

/-- The forms of undefined behavior our model detects.

    UB is a **first-class** semantic outcome, not a silent "anything goes".
    Every operation either succeeds, triggers a named UB, or raises a
    well-defined error. This is the key departure from C's informal semantics
    and the enabling condition for a sound verifier. -/
inductive UBKind where
  /-- Pointer arithmetic or memory access went outside block bounds. -/
  | outOfBounds      : BlockId → Offset → UBKind
  /-- Read or write through a pointer whose block has been freed. -/
  | useAfterFree     : BlockId → UBKind
  /-- Reading a byte that was never written (uninit propagates). -/
  | uninitRead       : Ptr → UBKind
  /-- `free` called on a block that was already freed. -/
  | doubleFree       : BlockId → UBKind
  /-- `free` called on a pointer that is null, interior, or unknown. -/
  | invalidFree      : Ptr → UBKind
  /-- Dereferencing the null pointer (block 0). -/
  | nullDeref        : UBKind
  /-- Access at a misaligned address. Fields: (pointer, required alignment). -/
  | misaligned       : Ptr → Nat → UBKind
  /-- Signed integer arithmetic overflow. -/
  | integerOverflow  : UBKind
  /-- Division or modulo with a zero divisor. -/
  | divisionByZero   : UBKind
  /-- Pointer arithmetic that escapes the source block. -/
  | ptrArithOOB      : UBKind
  /-- Type-based alias violation (TBAA): writing through one alias,
      reading through an incompatible alias. -/
  | aliasingViolation : UBKind
  deriving Repr

-- ---------------------------------------------------------------------------
-- Result monad
-- ---------------------------------------------------------------------------

/-- The result of a memory operation.

    Three outcomes reflect three distinct semantic situations:
    - `ok a`:   the operation completed normally and produced `a`.
    - `ub k`:   undefined behavior `k` was triggered. The operation has
                **no defined semantics**; the verifier must reject this path.
    - `err s`:  a well-defined runtime error (e.g., allocation failure). -/
inductive MemResult (α : Type) where
  | ok  : α → MemResult α
  | ub  : UBKind → MemResult α
  | err : String → MemResult α
  deriving Repr

namespace MemResult

instance : Functor MemResult where
  map f
    | ok a  => ok (f a)
    | ub k  => ub k
    | err s => err s

instance : Pure MemResult where
  pure := ok

/-- Sequential composition: propagate the first UB or error encountered. -/
instance : Bind MemResult where
  bind
    | ok a,  f => f a
    | ub k,  _ => ub k
    | err s, _ => err s

instance : Monad MemResult where

/-- Raise undefined behavior inside `do`-notation. -/
def throw {α : Type} (k : UBKind) : MemResult α := .ub k

/-- Lift an `Option` to `MemResult`, treating `none` as UB. -/
def ofOption {α : Type} (o : Option α) (k : UBKind) : MemResult α :=
  match o with
  | some a => ok a
  | none   => ub k

end MemResult

end LeanMVerify.Memory
