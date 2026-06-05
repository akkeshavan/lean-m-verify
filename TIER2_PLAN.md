# Tier 2: Automated Rust/C → Lean Verification Pipeline

This document records the plan for an end-to-end automated
verification pipeline that takes real Rust or C source code, extracts
its semantic representation, translates it to the LeanMVerify IR, and
discharges a Hoare-triple proof obligation.

The current state of the artefact is **Tier 1**: real source files
under `examples/{rust,c}/` map line-by-line to verified Lean IR
theorems, but the mapping is hand-curated.  Tier 2 closes the loop.

## Goals

By Tier 2 completion, a developer can:

```bash
cargo leanverify src/foo.rs       # Rust path
lmv-verify foo.c                  # C path
```

against a real source file, and either (a) get a "verified" success
badge, or (b) see exactly which proof obligation failed and where
in the source.

## Non-goals (deferred to Tier 3)

- General Rust (traits, generics, drop glue, closures, async).
- Concurrent or atomic code.
- Automatic spec inference / loop-invariant inference.
- Production-grade error messages (we provide developer-grade only).
- Five-figure LOC crates.

## Supported source subset (Tier 2 scope)

| Source feature                                       | Support  |
|------------------------------------------------------|----------|
| Rust: `fn` with `*mut T` pointer args                | ✓        |
| Rust: arithmetic, comparison, `offset`               | ✓        |
| Rust: forward control flow (single-arm match, `assert!`, single call) | ✓ |
| Rust: loops with user-supplied invariants            | stretch  |
| Rust: traits / generics / closures / drop / async    | ✗ (Tier 3) |
| C: `void*`, integer-typed pointer arithmetic         | ✓        |
| C: arithmetic, comparison, basic control flow        | ✓        |
| C: structs (as flat byte layouts)                    | stretch  |
| C: function pointers, recursion                      | ✗ (Tier 3) |

## Architecture

```
┌───────────────────────────────────────────────────────────────┐
│ Source (Rust)                                                 │
│   src/foo.rs                                                  │
│       │                                                       │
│       ▼ rustc + Charon (Aeneas's MIR extractor)              │
│   foo.mir.json                                                │
│       │                                                       │
│       ▼ tools/charon2lean/                                    │
│   foo_body.lean                                               │
│       │                                                       │
│       ▼ + specs/foo.lean (user-authored sidecar)              │
│   combined.lean                                               │
│       │                                                       │
│       ▼ lake build (Lean kernel)                              │
│   ✓ verified  /  ✗ unverified                                 │
└───────────────────────────────────────────────────────────────┘

┌───────────────────────────────────────────────────────────────┐
│ Source (C)                                                    │
│   foo.c                                                       │
│       │                                                       │
│       ▼ clang -emit-llvm -S -O0                               │
│   foo.ll                                                      │
│       │                                                       │
│       ▼ tools/llvm2lean/                                      │
│   foo_body.lean                                               │
│       │                                                       │
│       ▼ + specs/foo.lean                                      │
│   combined.lean                                               │
│       │                                                       │
│       ▼ lake build                                            │
│   ✓ verified  /  ✗ unverified                                 │
└───────────────────────────────────────────────────────────────┘
```

## Phases & milestones (14 weeks solo, full-time)

### Phase 0 — Foundation & demo crates (Weeks 1–2)

- **0.1** Install Charon (the Aeneas team's MIR extractor). Verify it
  produces JSON for a hello-world `add_one` function.
- **0.2** Confirm the Phase 0 demos (5 Rust + 5 C; already in
  `examples/`) round-trip through their respective extractors at the
  source level.
- **0.3** Establish baseline: every Phase 0 demo has a hand-translated
  Lean IR encoding (already true; see `examples/README.md`).
- **0.4** Document the supported-subset constraints precisely
  (operator list, terminator list, allocator model).

**Deliverable:** Phase 0 demos compile under stable rustc/clang;
hand-translated Lean baselines verify; supported-subset spec
checked in.

### Phase 1 — Charon → Lean translator (Weeks 3–6)

- **1.1** Set up `tools/charon2lean/` (Python + virtualenv).  Parse
  Charon's JSON output schema.
- **1.2** Write the AST mapping (line-for-line correspondence with the
  Lean source-of-truth in `LeanMVerify/MIR/Syntax.lean`):
  - Charon `Operand` → `LeanMVerify.MIR.Operand`
  - Charon `Rvalue` → `LeanMVerify.MIR.Rvalue`
  - Charon `Statement` → `LeanMVerify.MIR.StatementKind`
  - Charon `Terminator` → `LeanMVerify.MIR.Terminator` (rejecting
    unsupported variants with a clear error message)
  - Charon `Body` → `LeanMVerify.MIR.Body`
- **1.3** Local-index encoding: produce `"_0"`, `"_1"`, ... matching
  our `localName`.
- **1.4** Emit Lean syntax: each function becomes a
  `def fooBody : LeanMVerify.MIR.Body := ...` plus an IR-translation
  theorem `fooBody_translated := ...` calling `translateBody`.
- **1.5** Round-trip test: generated Lean for each Phase 0 demo must
  compile and produce the same `Body` as the hand-translated baseline
  (up to alpha-equivalence on local indices).
- **1.6** Diagnostics: reject unsupported MIR constructs with a clear
  error message naming the construct and source location.

**Deliverable:** `charon2lean rust_file.rs > out.lean` produces a
Lean file that, together with a user spec sidecar, kernel-checks.

### Phase 2 — `cargo leanverify` subcommand (Weeks 7–8)

- **2.1** Cargo subcommand binary in Rust (`cargo-leanverify`).
- **2.2** Spec file convention: for `src/foo.rs::bar`, look for
  `specs/foo/bar.lean` containing a precondition `P : SProp` and
  postcondition `Q : SProp`.
- **2.3** Pipeline orchestration:
  ```
  cargo leanverify src/foo.rs
    → rustc --emit=mir (via Charon)
    → charon2lean → out.lean
    → cat specs/foo/bar.lean out.lean > combined.lean
    → lake build combined.lean
    → report pass/fail
  ```
- **2.4** Per-function verification budget (timeout) + per-crate cache
  so unchanged functions are not re-verified.

**Deliverable:** `cargo leanverify` runs end-to-end on each Phase 0
Rust demo.

### Phase 3 — C frontend (Weeks 9–12)

Two options; **3a** recommended for credibility, **3b** as fallback.

#### Option 3a (recommended): clang LLVM IR → Lean

- **3a.1** Use `clang -emit-llvm -S -O0 foo.c -o foo.ll`.
- **3a.2** Write `tools/llvm2lean/` (Python or Rust) parsing textual
  LLVM IR.
- **3a.3** Map LLVM IR ops to our IR's operator subset; reject
  unsupported (vector ops, intrinsics, atomics).
- **3a.4** Map LLVM `getelementptr` → `ptrAdd` (with explicit
  type-size multiplication).
- **3a.5** Map LLVM `alloca`/`load`/`store`/`br`/`switch`/`call` to
  our IR's primitives.
- **3a.6** Round-trip test against hand-translated Phase 0 baselines.

#### Option 3b: hand-translation + traceability tooling

- **3b.1** Skip the C parser entirely.
- **3b.2** Develop a comment convention: each Lean IR statement
  carries a `-- C: foo.c:42` source-location pointer.
- **3b.3** A small `tools/c-trace-check.py` verifies that every Lean
  IR statement has a corresponding annotated comment.

**Deliverable:** C demos verify with their respective IR encoding.

### Phase 4 — Polish, CI, docs (Weeks 13–14)

- **4.1** GitHub Actions: build all demos, run `cargo leanverify` +
  `lmv-verify` on each, fail CI if any verification fails.
- **4.2** Basic counterexample reporting: when `lake build` fails on
  a `simp`/`omega` goal, surface the unproved obligation and
  approximate source location.
- **4.3** `README.md` walkthrough: take a fresh user from `git clone`
  to a verified `swap_i32` in 10 minutes.
- **4.4** Paper appendix describing pipeline architecture.

**Deliverable:** end-to-end automation, public docs, paper section.

## Risks & mitigations

| Risk                                                  | Likelihood | Mitigation |
|-------------------------------------------------------|------------|------------|
| Charon's JSON schema drifts                           | high       | Pin a specific Charon commit; document upgrade path |
| MIR has constructs we can't handle                    | certain    | Phase 0 enumerates supported subset; translator rejects others with clear errors |
| Lean compile times blow up                            | medium     | Per-function caching; Lake's incremental build; Mathlib slimming if needed |
| Spec authoring is too painful for non-Lean engineers  | high       | Acknowledge as a Tier 3 problem; don't try to solve in Tier 2 |
| LLVM IR maps imperfectly to our IR                    | medium     | Use `-O0`; document unsupported optimisations |

## Effort breakdown

| Phase                                       | Weeks | Cumulative |
|---------------------------------------------|-------|------------|
| Phase 0 (foundation + demos)                | 2     | 2          |
| Phase 1 (Charon → Lean)                     | 4     | 6          |
| Phase 2 (cargo subcommand)                  | 2     | 8          |
| Phase 3 (C frontend, Option 3a)             | 4     | 12         |
| Phase 4 (polish + CI + docs)                | 2     | 14         |

**Total: 14 weeks solo full-time** (~3.5 months).
With Option 3b, drops to ~11 weeks.

## Current state (Tier 1, as of this submission)

- `examples/rust/`: 5 real Rust source files (~150 LOC total) that
  compile with stable `rustc --edition=2021`.
- `examples/c/`: 5 real C source files (~150 LOC total) that compile
  with `clang -std=c11`.
- `examples/build-demos.sh`: smoke-test script that compiles every
  source file.
- Every demo carries a comment block documenting the line-by-line IR
  encoding and the specific Lean theorem that verifies it.
- The Lean theorems already exist and are kernel-checked
  (`LeanMVerify/TheoremProver/Examples.lean`,
  `LeanMVerify/BumpAllocator.lean`).

Tier 1 is the proof-of-concept that the IR encoding really does
correspond to live source code.  Tier 2 closes the loop end-to-end.
