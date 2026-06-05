import LeanMVerify.MIR.Syntax
import LeanMVerify.IR.Syntax
import LeanMVerify.IR.Semantics

/-!
# MIR → IR Translator

Translates a MIR function body into an IR `Stmt` that can be verified
using the Hoare logic and abstract interpreter developed in Phases 3–5.

## Variable naming convention

| MIR local | IR variable name |
|-----------|-----------------|
| `_0`      | `"_0"`           |
| `_1`      | `"_1"`           |
| `_n`      | `"_" ++ toString n` |

## Translation strategy (straight-line code)

| MIR construct                   | IR translation                             |
|---------------------------------|--------------------------------------------|
| `Operand.copy/move _n`          | `Expr.var "_n"`                            |
| `Operand.const (Scalar.int k)`  | `Expr.lit k`                               |
| `BinOp.add l r`                 | `Expr.add (tl) (tr)`                      |
| `BinOp.ne l r`                  | `Expr.not (Expr.eq (tl) (tr))`            |
| `StatementKind.assign d rv`     | `Stmt.assign "_d" (translateRvalue rv)`    |
| `StatementKind.storageLive/Dead`| `Stmt.skip`                                |

## CFG linearisation

`translateFrom body fuel bb visited` traverses the CFG starting at `bb`,
bounding recursion on `fuel`.  Back edges (detected via `visited`) are
terminated with `Stmt.skip`, which conservatively models them as
zero-trip loops.  Full loop support requires an invariant annotation
(see `while_spec` in `TheoremProver/IRHoare.lean`).

`translateBody` sets fuel to `body.blocks.length + 1`, which is sufficient
to visit every block exactly once in any acyclic CFG.
-/

namespace LeanMVerify.MIR

open LeanMVerify.IR

-- ===========================================================================
-- Section 1: Variable naming
-- ===========================================================================

/-- Convert a MIR local index to an IR variable name (`"_0"`, `"_1"`, …). -/
@[inline] def localName (n : LocalIdx) : String := "_" ++ toString n

/-- Convert a MIR place to an IR expression (variable read). -/
@[inline] def translatePlace (p : Place) : Expr := .var (localName p.local_)

-- ===========================================================================
-- Section 2: Operand, BinOp, UnOp, Rvalue translation
-- ===========================================================================

/-- Translate a MIR scalar constant to an IR expression. -/
def translateScalar : Scalar → Expr
  | .int n  => .lit n
  | .bool b => .blit b
  | .unit   => .lit 0

/-- Translate a MIR operand to an IR expression. -/
def translateOperand : Operand → Expr
  | .copy p | .move p => translatePlace p
  | .const s          => translateScalar s

/-- Translate a MIR binary operator applied to two IR expressions.

    Operators not in the IR (`ne`, `le`, `gt`, `ge`) are encoded using
    negation and reversal.  Bitwise operators (`bitAnd`, `bitOr`, etc.)
    are not in our IR and conservatively translate to `Expr.lit 0`. -/
def translateBinOp (op : BinOp) (l r : Expr) : Expr :=
  match op with
  | .add    => .add l r
  | .sub    => .sub l r
  | .mul    => .mul l r
  | .div    => .div l r
  | .eq     => .eq  l r
  | .ne     => .not (.eq l r)
  | .lt     => .lt  l r
  | .le     => .not (.lt r l)    -- l ≤ r  ↔  ¬(r < l)
  | .gt     => .lt  r l
  | .ge     => .not (.lt l r)    -- l ≥ r  ↔  ¬(l < r)
  | .offset => .ptrAdd l r
  | _       => .lit 0            -- bitwise / shift: not modelled

/-- Translate a MIR unary operator applied to an IR expression. -/
def translateUnOp (op : UnOp) (e : Expr) : Expr :=
  match op with
  | .not => .not e
  | .neg => .sub (.lit 0) e

/-- Translate a MIR rvalue to an IR expression. -/
def translateRvalue : Rvalue → Expr
  | .use op             => translateOperand op
  | .binaryOp op l r    => translateBinOp op (translateOperand l) (translateOperand r)
  | .unaryOp op operand => translateUnOp op (translateOperand operand)
  | .ref p | .rawPtr p  => translatePlace p
  | .cast .intToPtr op  => translateOperand op   -- treat as no-op (value passes through)
  | .cast .ptrToInt op  => .ptrToInt (translateOperand op)
  | .cast .intToInt op  => translateOperand op

-- ===========================================================================
-- Section 3: Statement translation (straight-line)
-- ===========================================================================

/-- Translate a single MIR statement to an IR statement. -/
def translateStatement : StatementKind → Stmt
  | .assign dest val => .assign (localName dest.local_) (translateRvalue val)
  | .storageLive _   => .skip
  | .storageDead _   => .skip
  | .noop            => .skip

/-- Translate a list of MIR statements into a sequenced IR statement. -/
def translateStatements : List StatementKind → Stmt
  | []        => .skip
  | [s]       => translateStatement s
  | s :: rest => .seq (translateStatement s) (translateStatements rest)

-- ===========================================================================
-- Section 4: CFG linearisation
-- ===========================================================================

/-- Translate the MIR body starting from basic block `bb`, using `fuel` as
    a recursion bound.  `visited` accumulates already-translated block
    indices to detect back edges (which become `Stmt.skip`).

    Termination argument: every recursive call uses `n` (the predecessor of
    `fuel = n + 1`), so `fuel` strictly decreases. -/
def translateFrom (body : Body) (fuel : Nat) (bb : BBIdx) (visited : List BBIdx) : Stmt :=
  match fuel with
  | 0        => .skip
  | n + 1 =>
    if visited.contains bb then
      .skip                                        -- back edge: conservative
    else
      match body.getBlock bb with
      | none       => .skip
      | some block =>
          let stmts := translateStatements block.stmts
          let vis'  := bb :: visited
          let rest  := match block.terminator with
            | .return_    => .skip
            | .unreachable => .skip
            | .goto target =>
                translateFrom body n target vis'
            | .switchInt disc targets otherwise =>
                match targets with
                | [(val, thenBB)] =>
                    -- Binary conditional
                    let cond := .eq (translateOperand disc) (.lit val)
                    .ite cond
                      (translateFrom body n thenBB vis')
                      (translateFrom body n otherwise vis')
                | _ =>
                    -- General switch: translate the default branch only
                    translateFrom body n otherwise vis'
            | .assert_ cond expected target =>
                let e     := translateOperand cond
                let check := if expected then e else .not e
                .seq (.assert_ check) (translateFrom body n target vis')
            | .call _ _ dest target =>
                -- Model external call: set the destination to 0 (matching
                -- MIR's execBody semantics) and continue to successor.
                .seq (.assign (localName dest.local_) (.lit 0))
                     (translateFrom body n target vis')
          .seq stmts rest
termination_by fuel

/-- Translate an entire MIR function body, starting from the entry block `bb0`.
    Fuel is set to `blocks.size + 1` — enough to visit every block once in
    any acyclic CFG. -/
def translateBody (body : Body) : Stmt :=
  translateFrom body (body.blocks.length + 1) 0 []

end LeanMVerify.MIR
