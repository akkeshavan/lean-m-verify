# LeanMVerify Project Memory

## Project Overview
Formal verification system for unsafe Rust/C in Lean 4. Target: ACM FAC publication.
Working dir: `/Users/anand.keshavan@postman.com/Projects/fun/lean-m-verify`

## Build System
- Lean v4.30.0, Lake v5.0.0
- Mathlib via Reservoir: `[[require]] name = "mathlib" scope = "leanprover-community"`
- Build: `lake build LeanMVerify` (Memory/SepLogic/IR core; ~3 min clean / <10s incr)
- Full phase build (incl. Analyser/TheoremProver/MIR): build each sub-module
  individually (`lake build LeanMVerify.Analyser`, etc.).  LeanMVerify.lean
  imports only the core three by design — Mathlib.Tactic is a heavy dep that
  only the upper phases require.
- Total: 32 files, ~6940 lines, 174 named theorems, **0 sorrys (admit-free)**.

## TOPLAS upgrade — Read-back case studies (partial #21)
- Two new sorry-free read-back case studies in `TheoremProver/Examples.lean`:
  - `store_load_correct`: allocate 4-byte cell, store 42, load it back as Int — postcondition `v = 42`.
  - `store_load_offset_correct`: same pattern through `ptrAdd` arithmetic.
- These are the first case studies in the suite that *read what they wrote*.
- Full linked-list library (insert/delete/search) deferred to #45 — requires multi-cell `loadBytes_storeBytes_diff_block` lemma plus heap loop invariants.
- Case-study count: 13 → 15.

## TOPLAS upgrade — Round-trip + transfer foundations (done)
- #33 typed-load round-trip: three sorry-free theorems in Memory/Lemmas.lean:
  - `loadBytes_storeBytes_same` — multi-byte read-after-write
  - `loadNat_storeNat_same` — typed-load round-trip (Nat)
  - `loadPtr_storePtr_same` — typed-load round-trip (Ptr; uses ptrByte representation)
- #32 PtrMem transfer functions (foundations laid):
  - `Memory.WellFormed` invariant: `nextId ≠ 0` AND `∀ b ≥ nextId, blocks.lookup b = none`
  - `Memory.WellFormed.block_lt_nextId` derived corollary
  - `Memory.WellFormed_empty`, `_alloc`, `_storeBytes` preservation theorems
  - `transferStmtPtr` static analysis API: per-constructor abstract state update
  - `transferStmtPtr_sound_skip` baseline soundness
  - Remaining per-constructor soundness (alloc/store/free/seq) tracked as #44 — requires threading WellFormed through existing transferStmt_sound proofs.
- Two new MemorySafetyExamples demos exhibit the round-trip directly:
  `store_load_roundtrip_demo` and `store_load_ptr_roundtrip_demo`.

## TOPLAS upgrade — Reviewer-feedback round (R-1..R-10, done)
External reviewer's "Major Revision" critique addressed across the paper. No code changes; paper-only.
- R-1 (admit-free consistency): rewrote stale "single remaining admit" paragraphs in §10 to celebrate the discharged proof and bound what remains.
- R-2 (pure_elim_sep/pure_pre): §4 remark now matches Table 4 (proved, kernel-checked).
- R-3 (loadNat round-trip): new §1.X subsection "Scope of the Program Logic: Construction, Not Computation" with `\label{sec:scope-limit}` defines the limit prominently; abstract has one explicit sentence pointing at it.
- R-4 (MIR forward-CFG qualifier): §8 title becomes "The MIR Connector (Forward-CFG Fragment)"; §8.4 becomes "Simulation Relation and Correctness (Forward-CFG)".
- R-5 (bridge preconditions-only): §4.6 subsection renamed "A First Bridge to IRTriple: Preconditions Only"; one-directionality stated as the operative limitation up-front.
- R-6 (while_/AbsEnv.top precision loss): new paragraph in §6 quantifying impact ("any while_-containing program receives stmtSafe=false on every loop").
- R-7 (Lean 4 ecosystem citations): §11 §"Lean 4 verification projects" expanded with LeanCP, cLean, CSLib, iris-lean, Verus/VerusBelt, VeriSoftBench paragraphs; 6 new BibTeX entries.
- R-8 (native_decide mechanism): new paragraph in §10 explaining native compilation, the 6 call sites, and the bounded trust-base expansion.
- R-9 (aliasingViolation status): §3.2 rewritten with explicit operational-status enumeration for every UBKind constructor.
- R-10 (reviewer-anticipated update): added a "Program logic cannot read its own writes" sub-concern to §10's reviewer-anticipated paragraph, defending the layered-architecture contribution while naming the limit.

## TOPLAS upgrade — Sprint 7 (done — paper polish)
- #24 Quantitative metrics: updated `tab:devstats` with current numbers (34 files, 7703 LOC, 202 theorems, 0 admits); added new `tab:buildmetrics` (build jobs, native_decide count, simp/decide/omega counts, proof:spec ratio).
- #26 Narrative restructuring: rewrote §1.3 contributions list around the integration story (C1: admit-free 5-layer stack; C2: `MemorySafe` end-to-end target; C3: proof-producing analyser; C4: SepLogic-IR bridge; C5: CFG-simulation MIR connector; C6: 13 case studies + C/Rust source; C7: reproducibility).
- #28 Pipeline diagram: added top-level `MemorySafe` end-to-end box + bottom-level SepLogic-IR bridge to the architecture figure; conclusion rewritten with current status + ordered open work.
- #30 Risk-mitigation pass: added §10 "Reviewer-anticipated concerns" subsection responding to the five most likely TOPLAS objections (parallel sandboxes / trivial AI / toy examples / many admits / not novel enough) with explicit pointers to where each is addressed.

## TOPLAS upgrade — Sprint 6 (done — partial scope)
- #20 Allocator case study: new file `LeanMVerify/MemorySafetyExamples.lean` exercises the end-to-end safety theorem on existing case studies:
  - `swap_memory_safe`, `safeDivStmt_memory_safe`, `increment_memory_safe`, `alloc_memory_safe`: one-line applications of `MemorySafe_of_no_ub` and `MemorySafe_of_stmtSafe`.
  - `alloc_store_memory_safe_demo`: full end-to-end composition using `MemorySafe_seq` + intermediate Hoare triple + `MemorySafe_of_PtrMem_store`.
- The full 200-300 LOC allocator with internal heap reads is blocked on `loadNat_storeNat_same` (loading what was just written), tracked as new task #33. Without it, only write-only and analyse-only programs are demonstrable; allocators that maintain state via memory (offset counter, free-list head) cannot read their own state back.

## TOPLAS upgrade — Sprint 5 (done)
- #18 End-to-end safety theorem: in `MemorySafety.lean`:
  - `MemorySafe_of_stmtSafe`: analyser certificate → MemorySafe
  - `MemorySafe_store_end_to_end`: combined analyser + PtrDomain → MemorySafe for stores
  - `MemorySafe_seq`: composition rule for sequences (uses intermediate IR Hoare triple)
  - `MemorySafe_ite`: composition rule for conditionals
  - All sorry-free; the framework now has a named end-to-end safety target with bridges from every layer.

## TOPLAS upgrade — Sprint 4 (done)
- #22 Heap-aware loop invariant: `while_lift_spec` in `SepLogic/Bridge.lean` — `IR.while_spec` restated for `HProp.lift` invariants. Enables SepLogic-style loop-invariant proofs at the IR level.
- #23 Memory-safety formalization: new file `LeanMVerify/MemorySafety.lean` with:
  - `UBKind.isMemory` (classifies UB constructors)
  - `MemorySafe : SProp → Stmt → Prop` predicate
  - `MemorySafe_consequence`, `MemorySafe_top_implies`, `MemorySafe_of_no_ub` algebra
  - `MemorySafe_skip` base case
  - `MemorySafe_of_PtrMem_store` / `_store_ptrAdd` / `_free` bridges from PtrDomain certificates

## TOPLAS upgrade — Sprint 3 (done)
- #19 SepLogic↔IR bridge extension:
  - `Heap.ofMemory_some_structural`: lifted heap → alive + in-bounds + lookup witness
  - `Heap.ofMemory_some_implies_validateAccess`: lifted heap + `p.block ≠ 0` → IR validateAccess succeeds
  - `pointsTo_lift_iff` + `pointsTo_lift_at`: bidirectional characterisation of lifted `p ↦ b`
  - `validateAccess_of_pointsTo_lift`: top-level bridge for SepLogic preconditions on IR programs
  - All sorry-free; foundational for future lifted store_spec/load_spec.

## TOPLAS upgrade — Sprint 2 (done)
- #16 CFG simulation: added `execBody` MIR CFG operational semantics; proved `translateFrom_correct` for SimpleForwardCFG (return_/unreachable/goto with target > bb); switchInt/assert_/call deferred as task #31.
- #17 Memory-aware AI domain: added `validateAccess_of_PtrMem_sound_at_offset`; extended `stmtSafeMem` to cover `.store (.ptrAdd (.var x) (.lit ofs)) _ n`; proved `stmtSafeMem_store_ptrAdd_no_ub` sorry-free. Automatic transfer functions deferred as task #32.

## TOPLAS upgrade — Sprint 1 (done)
- #29 TOPLAS reformat: acmJournal switched to TOPLAS; copyright/year metadata updated; compiles via tectonic.
- #27 Comparison tables: two tables (kernel-checked frameworks vs SMT-backed tools); added RustBelt, Bedrock2, CompCert; refs in references.bib.
- #15 decodeNat_encodeNat: PROVED via `Nat.testBit` argument. Pure `decodeBytesPure` helper + radix-256 expansion + `foldlM_body_congr` + `foldlM_ok_eq_foldl`. ~80 lines.
- #25 Automation: `extract_store m hs` macro shorthand for `obtain ... := liftMR_ok_inv hexec' ⟨_, rfl⟩`. Documented in TheoremProver/Examples.lean.
- Full upper-phase build (`lake build LeanMVerify.TheoremProver LeanMVerify.MIR LeanMVerify.SepLogic.Bridge`) = 2983 jobs.

## Phase Status (post-sorry-cleanup)
- **Phase 1 (Memory)**: DONE ✓ — `alloc_loadByte_uninit` now proved (added `m.nextId ≠ 0` hypothesis).
- **Phase 2 (SepLogic)**: DONE ✓ — no sorrys.
- **Phase 3 (IR)**: DONE ✓ — no sorrys.
- **Phase 4 (Analyser)**: DONE ✓ — `transferStmt_sound` while_ case proved (transferStmt while_ now returns `AbsEnv.top` — conservative but sound).
- **Phase 5 (TheoremProver)**: DONE ✓ — `stmtSafe_no_ub` mem-ops + while_ cases proved (stmtSafe now returns `false` for load/store/free/while_, matching paper claim).  PtrDomain extension still certifies store/free via `PtrMem` tracking.
- **Phase 6 (MIR connector)**: DONE ✓ — `translateBody_correct` proved under the restriction that block 0's terminator is `return_` or `unreachable` (multi-block CFG simulation remains future work).
- **Paper (ACM FAC)**: UPDATED — abstract, sorry audit, sections 01/06/08/09/10/12 reflect the new 1-sorry status, the `stmtSafe` redesign (now `false` for load/store/free/while_), the conservative `transferStmt` for `while_` (returns `AbsEnv.top`), and the restricted `translateBody_correct` (return_/unreachable terminators).

## Current Sorry Count: 1
1. `decodeNat_encodeNat` — Memory/Lemmas.lean:108 (radix-256 round-trip arithmetic; non-overlapping bit OR = ADD).

## Case studies status
All 12 case studies build cleanly:
- 8 original passing (increment_correct, swap_correct, swap_safe,
  alloc_nonnull, safeDivStmt_no_ub, unsafeDivStmt_not_certified,
  countdown_correct, two_alloc_no_alias, write_frame).
- 3 fixed in this session (alloc_store_correct, linked_list_node_correct,
  two_node_list_correct) — pattern: keep `Memory.storeNat` opaque,
  bind `liftMR` chain via `convert ... using N`, then case-split on
  each storeNat result with `exfalso; rw [hN] at hexec'; simp [liftMR] at hexec'`
  for ub/err branches.
- 1 new (doubly_linked_list_correct, 12-stmt 3-node DLL, ~90 LoC proof).

## SepLogic ↔ IRTriple bridge
`LeanMVerify/SepLogic/Bridge.lean` adds `Heap.ofMemory : Memory → Heap`,
`HProp.lift : HProp → SProp`, and three sorry-free theorems
(`emp_lift_init`, `skip_lift_spec`, `assign_lift_spec`).  This is the
smallest bridge that shows the two Hoare logics are not in conflict; full
load/store integration is future work.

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
- `LeanMVerify/Analyser/Semantics.lean` — evalAbsExpr, transferStmt (while_ → top), fixpointWhile (retained, unused), exprSafe, stmtSafe (load/store/free/while_ → false)
- `LeanMVerify/Analyser/Soundness.lean` — evalAbsExpr_sound, transferStmt_sound (all cases proved), env_set_sound
- `LeanMVerify/Analyser/PtrDomain.lean` — PtrMem allocation tracking, stmtSafeMem_store/free_no_ub (proved)
- `LeanMVerify/Analyser.lean` — re-export file (Domain + Semantics + Soundness)
- `LeanMVerify/TheoremProver/IRHoare.lean` — SProp, IRTriple, structural rules
- `LeanMVerify/TheoremProver/WP.lean` — wp transformer + soundness + monotonicity
- `LeanMVerify/TheoremProver/SafetyVerifier.lean` — stmtSafe_no_ub (all constructors proved; mem-ops/while_ via `stmtSafe = false`)
- `LeanMVerify/TheoremProver/Examples.lean` — 8 of 11 proofs build (alloc_store/linked_list_node/two_node_list need refresh)
- `LeanMVerify/MIR/Correctness.lean` — translateBody_correct restricted to return_/unreachable terminators
- `LeanMVerify/SepLogic/Examples.lean` — writeCmd, write_spec, write_frame (SepLogic ↦/∗ example, all sorry-free)

## Key Definitions
- `Heap = Ptr → Option Byte` (shallow embedding)
- `HProp = Heap → Prop`
- `HoareTriple P c Q = ∀ h h', P h → c h = some h' → Q h'`
- `Command = Heap → Option Heap`
- `exec : Nat → State → Stmt → Outcome` (fuel-based, pattern match on all 3 args)
- `BigStep s stmt out = ∃ fuel, exec fuel s stmt = out`
