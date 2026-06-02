# LeanMVerify Project Memory

## Project Overview
Formal verification system for unsafe Rust/C in Lean 4. Target: ACM FAC publication.
Working dir: `/Users/anand-air/projects/lean-m-verify`

## Build System
- Lean v4.30.0, Lake v5.0.0
- Mathlib via Reservoir: `[[require]] name = "mathlib" scope = "leanprover-community"`
- Build: `lake build LeanMVerify`
- Clean build time: ~3 min (712 jobs, MacBook Air M2); cached incremental: <10s
- Total: 23 files, 5900 lines, 147 named theorems, 5 admitted

## Phase Status
- **Phase 1 (Memory)**: DONE ✓ (2 sorrys: `decodeNat_encodeNat`, `alloc_loadByte_uninit`; `decodePtr_encodePtr` PROVED)
- **Phase 2 (SepLogic)**: DONE ✓ (`pure_elim_sep`, `pure_pre` PROVED; SepLogic/Examples.lean with writeCmd/write_spec/write_frame fully proved)
- **Phase 3 (IR)**: DONE ✓ (`exec_mono_fuel` PROVED)
- **Phase 4 (Analyser)**: DONE ✓ (1 sorry: `transferStmt_sound` while_ case; `intAbs_mul_sound` was never sorry)
- **Phase 5 (TheoremProver)**: DONE ✓ (`while_spec`, `wp_sound`, `assert_`/`ite` cases of `stmtSafe_no_ub` PROVED; 1 sorry: mem ops in stmtSafe_no_ub)
- **Phase 6 (MIR connector)**: DONE ✓ (`localName_injective` PROVED; 1 sorry: `translateBody_correct` CFG simulation)
- **Paper (ACM FAC)**: DONE ✓ (29 pages, 11 case studies, 5 remaining sorrys; Novelty A phrasing fixed)

## Current Sorry Count: 5
1. `decodeNat_encodeNat` — Memory/Lemmas.lean:108 (bit arithmetic)
2. `alloc_loadByte_uninit` — Memory/Lemmas.lean:381 (uninitialized bytes)
3. `transferStmt_sound` (while_ case) — Analyser/Soundness.lean:951 (loop fixpoint)
4. `stmtSafe_no_ub` (mem ops) — TheoremProver/SafetyVerifier.lean:151 (load/store/alloc/free/while_)
5. `translateBody_correct` — MIR/Correctness.lean:301 (CFG simulation)

## Critical Lean 4.30 Gotchas

### Option precedence
`a <|> b = none` parses as `a <|> (b = none)` — MUST write `(a <|> b) = none`

### Membership class (Lean 4.30)
`class Membership (α) (γ) where mem : γ → α → Prop` — REVERSED from intuition!
`p ∈ h` = `Membership.mem h p`. Instance: `⟨fun h p => Heap.mem p h⟩`

### ext tactic
`ext p` applies ALL extensionality lemmas including Option.ext — use `funext p` instead for Heap equality proofs.

### ⦃⦄ brackets
`⦃` (U+2983) is a Lean 4 binder token for semi-implicit args — CANNOT use in notations.

### Notation with { }
`{ }` in notation strings causes "invalid atom". Use different delimiters.

### Finmap API
`Finmap.lookup_insert_of_ne` has different arg order in Mathlib — use sorry with note.

### Nested struct literals in `have` type annotations (Lean 4.30)
`have h : f { outer with field := stuff { inner with ... } } = ...` causes parser error
"unexpected identifier; expected '}'" when struct literals are nested inside a `have` type.
Fix: use `set updBlk := { inner with ... }` before the `have` to name the inner block, avoiding nesting.

### `simp only [hUpdBlk_def]` doesn't reduce struct field access
After `set updBlk := { blk with bytes := f }`, `simp only [hUpdBlk_def]` rewrites `updBlk` to the
struct literal but doesn't further reduce `.bytes`. Fix: add explicit helper
`have hUpdBlk_bytes : updBlk.bytes = f := rfl` and use that in simp.

### MemResult bind_ok in Lemmas.lean
`MemResult.bind_ok` is defined as `private` in `TheoremProver/Examples.lean` only.
In `Memory/Lemmas.lean`, add a local `@[simp] private theorem mr_bind_ok` as the first thing in the namespace.

### Key Lean 4.30 stdlib lemmas
- `String.append_right_inj (s) : s ++ t₁ = s ++ t₂ ↔ t₁ = t₂` (in Init/Data/String/Defs.lean)
- `Nat.toString_eq_repr {n} : toString n = n.repr` (in Init/Data/Nat/ToString.lean) — `@[simp]`
- `Nat.repr_injective {m n} : m.repr = n.repr → m = n` (in Std/Data/String/ToNat.lean)
- `Nat.repr_inj {m n} : m.repr = n.repr ↔ m = n` (same file) — `@[simp]`

### `MemResult.throw` in simp
`def throw k := .ub k` is not `@[simp]`. After reductions leave `throw k = ub k`, add
`MemResult.throw` to the simp set: `simp [halive, ..., MemResult.throw]`.

### `unfold validateAccess` vs `simp only [validateAccess]`
`simp only [validateAccess]` often fails to reduce the match on `m.blocks.lookup`.
Use `unfold validateAccess; rw [if_neg hblock, hlookup]; simp [...]` instead.

### disjoint_comm name clash
Mathlib defines `_root_.disjoint_comm` as an iff. Always use `Heap.disjoint_comm` (our function).

### Namespace vs Type collision
`Memory.Memory` causes "Unknown identifier" when `open LeanMVerify.Memory`.
After opening, `Memory` IS the type. Use `open LeanMVerify.Memory` for IR files.

### mutual def + simp/show/rfl
`transferStmt`/`fixpointWhile` are in a `mutual` block. `show`, `rfl`, `exact h` by def eq don't work for their equations. Use `unfold transferStmt` (works!) or `simp only [transferStmt]` to reduce cases. `simp [exec]` at hexec (skip case) leaves `hexec : s = s'` (already injected).

### VarEnv.set unfolding
`simp only [VarEnv.set] at h` says "simp made no progress". Use `have h' : (if y = x then some v else env y) = ... := h` — definitional equality holds, so the `have` typechecks without extra tactics.

### exec definitional reduction
`def exec : Nat → State → Stmt → Outcome` with complex pattern matching does NOT
reduce by `rfl`. Use `simp [exec]` for all exec reduction lemmas.

### UBKind constructors
Most take arguments: `outOfBounds : BlockId → Offset → UBKind`,
`nullDeref : UBKind` (no args), `divisionByZero : UBKind` (no args).

## Key File Paths
- `LeanMVerify/Memory/Basic.lean` — Ptr, Byte, Block, UBKind, MemResult
- `LeanMVerify/Memory/Operations.lean` — Memory struct, alloc/free/load/store
- `LeanMVerify/Memory/Encoding.lean` — encodeNat, decodeNat, loadNat, storeNat (in LeanMVerify.Memory namespace, NOT Encoding.*)
- `LeanMVerify/SepLogic/Heap.lean` — Heap = Ptr → Option Byte, Disjoint, union
- `LeanMVerify/SepLogic/Connectives.lean` — HProp, emp, ↦, ∗, -∗, ⌜φ⌝
- `LeanMVerify/SepLogic/Properties.lean` — algebraic laws
- `LeanMVerify/SepLogic/HoareTriple.lean` — HoareTriple P c Q (no notation — ⊨{} causes errors)
- `LeanMVerify/IR/Syntax.lean` — Val, Expr, Stmt, State, VarEnv
- `LeanMVerify/IR/Semantics.lean` — evalExpr, exec (fuelled), BigStep, Outcome
- `LeanMVerify/Analyser/Domain.lean` — IntAbs, BoolAbs, AbsVal, AbsEnv, widenEnv
- `LeanMVerify/Analyser/Semantics.lean` — evalAbsExpr, transferStmt, fixpointWhile (mutual), exprSafe
- `LeanMVerify/Analyser/Soundness.lean` — evalAbsExpr_sound, transferStmt_sound, env_set_sound
- `LeanMVerify/Analyser.lean` — re-export file (Domain + Semantics + Soundness)
- `LeanMVerify/TheoremProver/IRHoare.lean` — SProp, IRTriple, structural rules
- `LeanMVerify/TheoremProver/WP.lean` — wp transformer + soundness + monotonicity
- `LeanMVerify/TheoremProver/SafetyVerifier.lean` — stmtSafe_no_ub (skip/assign/seq proved)
- `LeanMVerify/TheoremProver/Examples.lean` — increment_correct, swap_correct, swap_safe, alloc_nonnull, safeDivStmt_no_ub, unsafeDivStmt_not_certified
- `LeanMVerify/SepLogic/Examples.lean` — writeCmd, write_spec, write_frame (SepLogic ↦/∗ example, all sorry-free)

## Key Definitions
- `Heap = Ptr → Option Byte` (shallow embedding)
- `HProp = Heap → Prop`
- `HoareTriple P c Q = ∀ h h', P h → c h = some h' → Q h'`
- `Command = Heap → Option Heap`
- `exec : Nat → State → Stmt → Outcome` (fuel-based, pattern match on all 3 args)
- `BigStep s stmt out = ∃ fuel, exec fuel s stmt = out`
