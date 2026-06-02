import LeanMVerify.MIR.Syntax
import LeanMVerify.IR.Syntax
import LeanMVerify.Memory.Operations

/-!
# MIR Operational Semantics

Defines execution semantics for the non-branching part of MIR
(statements within a basic block).  Terminator execution and
CFG traversal are handled by the translator.

## Execution state

`MIRState` mirrors `IR.State`:
- `locals : LocalIdx → Option IR.Val` — the local variable store.
- `mem    : Memory` — the heap (same type as in the IR).

## Evaluation

- `evalScalar`, `evalOperand`, `evalRvalue` — pure expression evaluation.
- `evalBinOp`, `evalUnOp` — operator application (return `none` on error).
- `execStatement`, `execStatements` — statement execution (return `Option MIRState`).
-/

namespace LeanMVerify.MIR

open LeanMVerify.IR (Val)
open LeanMVerify.Memory

-- ===========================================================================
-- Section 1: MIR execution state
-- ===========================================================================

/-- MIR execution state: a partial map from local indices to values
    and the shared heap. -/
structure MIRState where
  locals : LocalIdx → Option Val
  mem    : Memory

/-- The empty MIR state. -/
def MIRState.empty : MIRState :=
  { locals := fun _ => none, mem := Memory.empty }

/-- Update a single local variable. -/
def MIRState.setLocal (ms : MIRState) (n : LocalIdx) (v : Val) : MIRState :=
  { ms with locals := fun k => if k = n then some v else ms.locals k }

-- ===========================================================================
-- Section 2: Operand and rvalue evaluation
-- ===========================================================================

/-- Evaluate a MIR scalar constant. -/
def evalScalar : Scalar → Val
  | .int n  => .int n
  | .bool b => .bool b
  | .unit   => .int 0    -- unit encoded as 0

/-- Evaluate a MIR binary operation on two concrete values.
    Returns `none` on type mismatch or division by zero. -/
def evalBinOp : BinOp → Val → Val → Option Val
  | .add,    .int a,  .int b  => some (.int (a + b))
  | .sub,    .int a,  .int b  => some (.int (a - b))
  | .mul,    .int a,  .int b  => some (.int (a * b))
  | .div,    .int _,  .int 0  => none
  | .div,    .int a,  .int b  => some (.int (a / b))
  | .eq,     .int a,  .int b  => some (.bool (a == b))
  | .eq,     .bool a, .bool b => some (.bool (a == b))
  | .ne,     .int a,  .int b  => some (.bool !(a == b))
  | .ne,     .bool a, .bool b => some (.bool !(a == b))
  | .lt,     .int a,  .int b  => some (.bool (a < b))
  | .le,     .int a,  .int b  => some (.bool !(b < a))
  | .gt,     .int a,  .int b  => some (.bool (b < a))
  | .ge,     .int a,  .int b  => some (.bool !(a < b))
  | .offset, .ptr p,  .int n  => some (.ptr (Ptr.add p n))
  | _, _, _                   => none

/-- Evaluate a MIR unary operation. -/
def evalUnOp : UnOp → Val → Option Val
  | .not, .bool b => some (.bool (!b))
  | .neg, .int n  => some (.int (-n))
  | _, _          => none

/-- Evaluate a MIR operand in a given state. -/
def evalOperand (ms : MIRState) : Operand → Option Val
  | .copy p | .move p => ms.locals p.local_
  | .const s          => some (evalScalar s)

/-- Evaluate a MIR rvalue in a given state. -/
def evalRvalue (ms : MIRState) : Rvalue → Option Val
  | .use op             => evalOperand ms op
  | .binaryOp op l r    => do
      let lv ← evalOperand ms l
      let rv ← evalOperand ms r
      evalBinOp op lv rv
  | .unaryOp op operand => do
      let v ← evalOperand ms operand
      evalUnOp op v
  | .ref p | .rawPtr p  => evalOperand ms (.copy p)
  | .cast .intToPtr op  => evalOperand ms op
  | .cast .ptrToInt op  => do
      let v ← evalOperand ms op
      match v with
      | .ptr p => some (.int (Int.ofNat p.offset))
      | _      => none
  | .cast .intToInt op  => evalOperand ms op

-- ===========================================================================
-- Section 3: Statement execution
-- ===========================================================================

/-- Execute a single MIR statement.  Returns `none` on error. -/
def execStatement (ms : MIRState) : StatementKind → Option MIRState
  | .assign dest val => do
      let v ← evalRvalue ms val
      some (ms.setLocal dest.local_ v)
  | .storageLive _   => some ms
  | .storageDead _   => some ms
  | .noop            => some ms

/-- Execute a list of MIR statements left-to-right. -/
def execStatements (ms : MIRState) : List StatementKind → Option MIRState
  | []        => some ms
  | s :: rest => do
      let ms' ← execStatement ms s
      execStatements ms' rest

end LeanMVerify.MIR
