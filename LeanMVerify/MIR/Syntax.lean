/-!
# MIR Syntax: A Subset of Rust's Mid-level IR

Defines the abstract syntax tree (AST) for a realistic subset of Rust's
MIR (Mid-level Intermediate Representation), as emitted by `rustc`.

## Overview

MIR is a control-flow graph (CFG) of basic blocks. Each basic block
contains a sequence of `StatementKind`s followed by a `Terminator`.

## Correspondence with `rustc` MIR

| MIR concept              | This model                                  |
|--------------------------|---------------------------------------------|
| `_0`                     | `LocalIdx = 0` (return value)               |
| `_1`, `_2`, …            | function arguments                          |
| `_k` (k ≥ arg_count + 1)| compiler-introduced temporaries             |
| `Rvalue::Use`            | `Rvalue.use`                                |
| `Rvalue::BinaryOp`       | `Rvalue.binaryOp`                           |
| `Terminator::Goto`       | `Terminator.goto`                           |
| `Terminator::SwitchInt`  | `Terminator.switchInt`                      |
-/

namespace LeanMVerify.MIR

-- ===========================================================================
-- Indices
-- ===========================================================================

/-- Index of a MIR local variable (`_0`, `_1`, …). -/
abbrev LocalIdx := Nat

/-- Index of a basic block (`bb0`, `bb1`, …). -/
abbrev BBIdx := Nat

-- ===========================================================================
-- Scalar constants
-- ===========================================================================

/-- Scalar compile-time constants in MIR. -/
inductive Scalar where
  | int  (n : Int)
  | bool (b : Bool)
  | unit
deriving Repr, DecidableEq

-- ===========================================================================
-- Places and operands
-- ===========================================================================

/-- A MIR **place** — a location that can be read or written.
    Simplified: only local variables; field/index projections are not modelled. -/
structure Place where
  local_ : LocalIdx
deriving Repr, DecidableEq

/-- A MIR **operand**: an input to an rvalue or a terminator.
    `copy` and `move` are semantically identical in our model. -/
inductive Operand where
  | copy  (p : Place)
  | move  (p : Place)
  | const (s : Scalar)
deriving Repr

-- ===========================================================================
-- Operators
-- ===========================================================================

/-- MIR binary operators. -/
inductive BinOp where
  | add | sub | mul | div
  | eq  | ne  | lt  | le  | gt  | ge
  | bitAnd | bitOr | bitXor | shl | shr
  | offset   -- pointer arithmetic: `ptr + isize`
deriving Repr, DecidableEq

/-- MIR unary operators. -/
inductive UnOp where
  | not | neg
deriving Repr, DecidableEq

/-- MIR cast kinds (simplified subset). -/
inductive CastKind where
  | intToInt   -- widening / narrowing integer cast
  | intToPtr   -- `n as *mut T`
  | ptrToInt   -- `p as usize`
deriving Repr, DecidableEq

-- ===========================================================================
-- Rvalues
-- ===========================================================================

/-- The right-hand side of a MIR assignment statement. -/
inductive Rvalue where
  | use      (op : Operand)
  | binaryOp (op : BinOp) (left right : Operand)
  | unaryOp  (op : UnOp)  (operand : Operand)
  | ref      (p : Place)           -- shared reference `&x` (simplified)
  | rawPtr   (p : Place)           -- raw pointer `&raw mut x`
  | cast     (kind : CastKind) (op : Operand)
deriving Repr

-- ===========================================================================
-- Statements
-- ===========================================================================

/-- A single non-branching MIR statement. -/
inductive StatementKind where
  | assign      (dest : Place) (val : Rvalue)
  | storageLive (idx : LocalIdx)   -- no-op in our model
  | storageDead (idx : LocalIdx)   -- no-op in our model
  | noop
deriving Repr

-- ===========================================================================
-- Terminators
-- ===========================================================================

/-- The terminator of a basic block: determines successor blocks. -/
inductive Terminator where
  | goto        (target : BBIdx)
  | return_
  | switchInt   (disc : Operand) (targets : List (Int × BBIdx)) (otherwise : BBIdx)
  | call        (func : String) (args : List Operand) (dest : Place) (target : BBIdx)
  | assert_     (cond : Operand) (expected : Bool) (target : BBIdx)
  | unreachable
deriving Repr

-- ===========================================================================
-- Basic blocks and body
-- ===========================================================================

/-- A MIR basic block: statements followed by a terminator. -/
structure BasicBlock where
  stmts      : List StatementKind
  terminator : Terminator
deriving Repr

/-- A local variable declaration (debug information). -/
structure LocalDecl where
  idx  : LocalIdx
  name : Option String   -- source-level name if available
deriving Repr

/-- Optional list element access by index. -/
def listGet? : List α → Nat → Option α
  | [],     _     => none
  | a :: _, 0     => some a
  | _ :: l, n + 1 => listGet? l n

/-- A MIR function body. -/
structure Body where
  /-- `_0` = return value; `_1 .. _nargs` = arguments; rest = temporaries. -/
  locals : List LocalDecl
  /-- Basic blocks indexed by `BBIdx`; `bb0` is always the entry block. -/
  blocks : List BasicBlock
deriving Repr

/-- Look up a basic block by index. -/
def Body.getBlock (body : Body) (bb : BBIdx) : Option BasicBlock :=
  listGet? body.blocks bb

end LeanMVerify.MIR
