import LeanMVerify.Memory.Operations

/-!
# IR Syntax: IMP + Pointers

A minimal imperative language with pointer operations, suitable for modelling
the "interesting" fragment of unsafe Rust / C.

## Design choices

- **Variables**: named by `String`, looked up in a `VarEnv`.
- **Values**: integers, pointers, booleans.
- **Expressions**: pure (no side effects, no memory access).
- **Statements**: sequencing, branching, looping, memory load/store,
  allocation, and deallocation.
- **Sizes**: load and store carry an explicit byte-count `n : Nat` so that
  we can verify typed accesses without baking in a fixed word size.
-/

namespace LeanMVerify.IR

open LeanMVerify.Memory

-- ---------------------------------------------------------------------------
-- Values
-- ---------------------------------------------------------------------------

/-- Runtime values in the IR.
    - `int n`  — a machine integer (arbitrary precision for now; can be refined
                  to `Fin (2^64)` for fixed-width semantics).
    - `ptr p`  — a typed pointer with block provenance.
    - `bool b` — a boolean (result of comparisons). -/
inductive Val where
  | int  (n : Int)
  | ptr  (p : Ptr)
  | bool (b : Bool)
deriving Repr, DecidableEq

-- ---------------------------------------------------------------------------
-- Variable environment
-- ---------------------------------------------------------------------------

/-- A variable environment maps variable names to optional values.
    `none` means the variable is declared but uninitialized (or absent). -/
def VarEnv := String → Option Val

def VarEnv.empty : VarEnv := fun _ => none

def VarEnv.set (env : VarEnv) (x : String) (v : Val) : VarEnv :=
  fun y => if y = x then some v else env y

def VarEnv.get (env : VarEnv) (x : String) : Option Val := env x

-- ---------------------------------------------------------------------------
-- Expressions
-- ---------------------------------------------------------------------------

/-- Pure expressions: no memory access, no side effects.
    All memory reads are performed by `Stmt.load`.
    This keeps expressions easy to reason about equationally. -/
inductive Expr where
  /-- Integer literal. -/
  | lit    (n : Int)
  /-- Boolean literal. -/
  | blit   (b : Bool)
  /-- Null pointer literal. -/
  | null
  /-- Variable read. -/
  | var    (x : String)
  /-- Integer addition. -/
  | add    (e1 e2 : Expr)
  /-- Integer subtraction. -/
  | sub    (e1 e2 : Expr)
  /-- Integer multiplication. -/
  | mul    (e1 e2 : Expr)
  /-- Integer division (div-by-zero is UB). -/
  | div    (e1 e2 : Expr)
  /-- Equality comparison (works on ints and bools). -/
  | eq     (e1 e2 : Expr)
  /-- Integer less-than. -/
  | lt     (e1 e2 : Expr)
  /-- Boolean negation. -/
  | not    (e : Expr)
  /-- Boolean conjunction. -/
  | and    (e1 e2 : Expr)
  /-- Pointer offset: `ptrAdd p n` ≡ `p + n` in C pointer arithmetic. -/
  | ptrAdd (p : Expr) (offset : Expr)
  /-- Cast an integer to a pointer (unsafe; carries provenance from a block). -/
  | intToPtr (e : Expr)
  /-- Get the integer offset of a pointer. -/
  | ptrToInt (e : Expr)
deriving Repr, DecidableEq

-- ---------------------------------------------------------------------------
-- Statements
-- ---------------------------------------------------------------------------

/-- Statements: the effectful fragment of the language.
    Memory operations carry explicit sizes (in bytes). -/
inductive Stmt where
  /-- No-op. -/
  | skip
  /-- Variable assignment: `x := e`. -/
  | assign  (x : String) (e : Expr)
  /-- Heap load: `x := load(ptr, n)` reads `n` bytes from `*ptr` into `x`.
      For `n = 4` (u32) / `n = 8` (u64), the bytes are little-endian decoded. -/
  | load    (x : String) (ptr : Expr) (n : Nat)
  /-- Heap store: `store(ptr, val, n)` writes `n` bytes of `val` to `*ptr`. -/
  | store   (ptr : Expr) (val : Expr) (n : Nat)
  /-- Allocation: `x := alloc(n)` allocates `n` bytes, returns a pointer. -/
  | alloc   (x : String) (n : Expr)
  /-- Deallocation: `free(ptr)` frees the block pointed to by `ptr`. -/
  | free    (ptr : Expr)
  /-- Sequential composition. -/
  | seq     (s1 s2 : Stmt)
  /-- Conditional: `if cond then s1 else s2`. -/
  | ite     (cond : Expr) (s1 s2 : Stmt)
  /-- While loop: `while cond do body`. -/
  | while_  (cond : Expr) (body : Stmt)
  /-- Assert: `assert(cond)` — UB if `cond` is false (models safety checks). -/
  | assert_ (cond : Expr)
deriving Repr, DecidableEq

-- ---------------------------------------------------------------------------
-- Notation shorthands
-- ---------------------------------------------------------------------------

-- Sequential composition with semicolon
infixr:10 " ;; " => Stmt.seq

-- ---------------------------------------------------------------------------
-- Program state
-- ---------------------------------------------------------------------------

/-- The entire execution state: variable environment + heap. -/
structure State where
  env : VarEnv
  mem : Memory

/-- Initial (empty) state. -/
def State.init : State := { env := VarEnv.empty, mem := Memory.empty }

/-- Update the variable environment component. -/
def State.setVar (s : State) (x : String) (v : Val) : State :=
  { s with env := s.env.set x v }

/-- Update the memory component. -/
def State.setMem (s : State) (m : Memory) : State :=
  { s with mem := m }

end LeanMVerify.IR
