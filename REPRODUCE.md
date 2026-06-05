# Reproducing the LeanMVerify Paper Claims

This document walks through reproducing every quantitative claim,
table, and theorem statement in the paper *LeanMVerify: A Lean 4
Foundation for Memory-Safe Reasoning about a Restricted Sequential
Unsafe Pointer IR*.

## Quick start

```bash
# 1. Install the Lean toolchain via elan (one-time setup).
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
elan default leanprover/lean4:v4.30.0

# 2. Build the artefact (kernel-checks every theorem).
lake build LeanMVerify

# 3. Build the upper-phase targets (Analyser, TheoremProver, MIR,
#    MemorySafety, SepLogic.Bridge, BumpAllocator, Memcpy, LinkedList).
lake build \
  LeanMVerify.Analyser \
  LeanMVerify.Analyser.PtrDomain \
  LeanMVerify.TheoremProver \
  LeanMVerify.MIR \
  LeanMVerify.SepLogic.Bridge \
  LeanMVerify.MemorySafety \
  LeanMVerify.MemorySafetyExamples \
  LeanMVerify.BumpAllocator \
  LeanMVerify.Memcpy \
  LeanMVerify.LinkedList

# 4. Regenerate canonical paper counts (files, LOC, theorems, sorry count).
./scripts/regenerate-counts.sh

# 5. Verify the Tier-1 source demos compile under stable rustc/clang.
cd examples && ./build-demos.sh
```

## Expected output

A successful clean build prints `Build completed successfully` with
approximately 2,992 elaboration jobs across all targets.  The core
build (step 2) finishes in ~3 minutes on a MacBook Air M2; the
upper-phase build (step 3) adds another ~3 minutes.  Incremental
rebuilds for unchanged source files are under 10 seconds.

The `regenerate-counts.sh` output should be:

```
LeanMVerify artefact counts
-------------------------------------------------------------
  Lean source files          : 37
  Total lines of Lean source : 9489
  Named theorems / lemmas    : 207
  Actual sorry/admit uses    : 0  (target: 0)
```

These four numbers are the canonical figures used throughout the
paper (abstract, §1, §10, §12, conclusion).

## Theorem-to-paper mapping

Every theorem named in the paper exists at the cited file path:

| Paper reference                                | Lean location |
|------------------------------------------------|---------------|
| Theorem `evalAbsExpr_sound` (§6)               | `Analyser/Soundness.lean` |
| Theorem `transferStmt_sound` (§6)              | `Analyser/Soundness.lean` |
| Theorem `stmtSafe_no_ub` (§7)                  | `TheoremProver/SafetyVerifier.lean` |
| Theorem `wp_sound` (§7)                        | `TheoremProver/WP.lean` |
| Theorem `while_spec` (§7)                      | `TheoremProver/IRHoare.lean` |
| Theorem `loadNat_storeNat_same` (§1.4, §10.5)  | `Memory/Lemmas.lean` |
| Theorem `loadPtr_storePtr_same` (§1.4)         | `Memory/Lemmas.lean` |
| Theorem `decodeNat_encodeNat` (§10.5)          | `Memory/Lemmas.lean` |
| Theorem `loadBytes_storeBytes_diff_block`      | `Memory/Lemmas.lean` |
| Theorem `evalRvalue_correct` (§8)              | `MIR/Correctness.lean` |
| Theorem `translateFrom_correct` (§8.4)         | `MIR/Correctness.lean` |
| Theorem `localName_injective` (§8)             | `MIR/Correctness.lean` |
| Theorem `MemorySafe_of_stmtSafe` (§10.3)       | `MemorySafety.lean` |
| Theorem `MemorySafe_of_PtrMem_*` (§10.3)       | `MemorySafety.lean` |
| Theorem `MemorySafe_seq` / `_ite` (§10.3)      | `MemorySafety.lean` |
| Master Theorem 10.1                             | `MemorySafety.lean` |
| Theorem `bumpInit_post` (§9.14)                | `BumpAllocator.lean` |
| Theorem `bumpAlloc_step` (§9.14)               | `BumpAllocator.lean` |
| Theorem `bump_first_alloc_correct` (§9.14)     | `BumpAllocator.lean` |
| Theorem `bump_two_alloc_distinct` (§9.14)      | `BumpAllocator.lean` |
| Theorem `memcpy4_42_correct` (§9.15)           | `Memcpy.lean` |
| Theorem `list2_head_read_correct` (§9.15)      | `LinkedList.lean` |

## Reproducing specific tables

* **Table 1 (`tab:devstats`, layer breakdown)**: `find LeanMVerify/Memory -name "*.lean" | wc -l` etc., per-layer.  The script `scripts/regenerate-counts.sh` reports the totals; per-layer breakdown is hand-computed and reflected in the LaTeX source.
* **Table 2 (`tab:buildmetrics`)**: hardware-specific; reproduce by running `time lake build LeanMVerify` and counting `native_decide` invocations via `grep -rE "\bnative_decide\b" LeanMVerify --include="*.lean" | wc -l`.
* **Table 3 (`tab:programs`)**: each row corresponds to a theorem in the locations listed above.
* **Table 4 (`tab:sorry`)**: `./scripts/regenerate-counts.sh` reports the live sorry count; expected output is 0.
* **Table 5 (`tab:effort`)**: proof LOC per theorem; reproduce via `awk` between consecutive `^theorem` or `^lemma` declarations in each file.
* **Table `tab:coverage` (§10)**: the coverage matrix maps each case study to the proof mechanism it uses; values are derived from the case-study Lean files.

## Reproducing the Tier-1 source-language traceability

```bash
cd examples
./build-demos.sh
```

This script invokes `rustc --edition=2021 --crate-type=lib` on every
`.rs` file in `examples/rust/` and `clang -std=c11 -c` on every
`.c` file in `examples/c/`.  Expected output: no errors.  Every
source file carries a comment block linking it to the Lean theorem
that verifies its IR encoding.

## Reproducing the sorry-free claim

```bash
grep -rE "\bsorry\b|\badmit\b" LeanMVerify/ --include="*.lean" | \
  grep -v "\\\`sorry\\\`" | grep -v ":[0-9]*:[[:space:]]*--" | \
  grep -v ":[0-9]*:[[:space:]]*/-"
```

Expected output: empty (no actual `sorry` or `admit` invocations;
only comment/docstring mentions remain, which are excluded by the
filter).

## Hardware and software environment

The build was tested on:

* Apple Silicon (M2) / macOS — Lean 4.30.0 installed via `elan`.

Linux and Windows builds have not been independently verified by
the authors. The artefact pins the Lean toolchain via
`lean-toolchain` and resolves all dependencies through `lake`'s
self-contained mechanism, so portability is expected but not
asserted.

Lean 4 version: 4.30.0.  Lake 5.0.0 (bundled).  Mathlib commit
pinned by `lakefile.toml` / `lake-manifest.json`.  No external SMT
solver, no Python runtime, no proprietary tooling.

## Threats to reproducibility

* Build timings are hardware-dependent (we report numbers from a
  single MacBook Air M2; expect ±50% variation).
* Mathlib elaboration dominates initial build time; subsequent
  builds benefit from Lake's cache.
* `native_decide` results depend on the host C compiler; expected
  to be deterministic across platforms but if a discrepancy
  arises, the slower-but-kernel-only `decide` tactic can replace
  the six call sites.

For any reproducibility issue, please file an issue against the
public repository at https://github.com/akkeshavan/lean-m-verify
(DOI: https://doi.org/10.5281/zenodo.20555419).
