# LeanMVerify

A Lean 4 foundation for memory-safe reasoning about a restricted
sequential unsafe pointer IR.

LeanMVerify is an admit-free Lean 4 framework that combines, in one
kernel-checked development, a CompCert-style provenance-tagged byte
memory model, a shallow separation logic, an IMP-with-pointers IR,
a partial-correctness Hoare logic, and a proof-producing abstract
interpreter — all bridged through a named end property `MemorySafe`.

The accompanying paper is in [`paper-fac/main.pdf`](paper-fac/main.pdf).
This README is a third-party setup and verification guide.

---

## Status at a glance

|                                       |                          |
|---------------------------------------|--------------------------|
| Lean source files                     | 37                       |
| Total lines of Lean                   | 9,489                    |
| Named theorems / lemmas               | 207                      |
| `sorry` / `admit` uses                | **0** (admit-free)       |
| Lean toolchain                        | 4.30.0 (pinned)          |
| Mathlib                               | via Reservoir            |
| License                               | Apache-2.0 (see `LICENSE`) |

Regenerate the counts at any time:
```bash
./scripts/regenerate-counts.sh
```

---

## Prerequisites

You need **only one thing**: the Lean 4 toolchain installer `elan`.

### Install `elan`

* **macOS / Linux**:
  ```bash
  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
  ```
  Press Enter to accept the default installation, then either restart
  your shell or run `source $HOME/.elan/env`.

* **Windows**: download `elan-init.exe` from
  <https://github.com/leanprover/elan/releases> and run it.

`elan` is to Lean what `rustup` is to Rust. It manages multiple Lean
versions and reads the project's pinned version from `lean-toolchain`.

### Verify the install

```bash
elan --version
lean --version    # may take a few seconds the first time
```

The first invocation of `lean` triggers `elan` to download Lean 4.30.0
(approximately 200 MB).

### Disk space and platform notes

* **Disk**: ~3 GB total (Lean 4.30.0 ~200 MB; Mathlib cache ~2 GB;
  artefact build outputs ~500 MB).
* **RAM**: ~4 GB peak during Mathlib elaboration. Builds on 8 GB
  laptops; 16 GB+ recommended for comfort.
* **Tested platform**: macOS (Apple Silicon, arm64), Lean 4.30.0
  installed via `elan`. The build has not been independently
  verified on Linux or Windows; in principle the `elan`-pinned
  toolchain plus `lake`'s self-contained dependency management
  should make the artefact portable, but we have not run it
  ourselves on those platforms.  Reports of successful (or
  unsuccessful) builds on other platforms are welcome.

---

## Quick start

From a fresh clone:

```bash
git clone <repo-url> lean-m-verify
cd lean-m-verify
lake build LeanMVerify
```

The first build downloads Mathlib (approximately 1 GB of source +
caches) and takes 5–15 minutes on a modern laptop. Subsequent
incremental builds are under 10 seconds.

A successful build ends with:
```
Build completed successfully
```

That single command **kernel-checks every theorem in the core
layers** (Memory, SepLogic, IR). It is the primary reproducibility
certificate.

---

## Full verification (all layers)

To kernel-check every layer including the upper phases (Analyser,
Hoare logic, MIR connector, MemorySafety, capstones), build each
target individually:

```bash
lake build LeanMVerify.Analyser
lake build LeanMVerify.Analyser.PtrDomain
lake build LeanMVerify.TheoremProver
lake build LeanMVerify.MIR
lake build LeanMVerify.SepLogic.Bridge
lake build LeanMVerify.MemorySafety
lake build LeanMVerify.MemorySafetyExamples
lake build LeanMVerify.BumpAllocator
lake build LeanMVerify.Memcpy
lake build LeanMVerify.LinkedList
```

A full upper-phase build produces approximately 2,990 elaboration
jobs and takes 3–6 minutes after the core build is warm.

The upper phases require `Mathlib.Tactic` and are deliberately
separated from the core build so the core stays fast.

---

## Verify "admit-free" status

The artefact claims **zero `sorry` and zero `admit`** in proof
positions. To verify independently:

```bash
./scripts/regenerate-counts.sh
```

Expected output ends with:
```
Verify zero sorry/admit:
    YES (artefact is admit-free)
```

The script ignores `sorry` / `admit` appearing inside comments and
docstrings (which are mentions, not proof obligations).

If you want to audit by hand:
```bash
grep -rE '\bsorry\b|\badmit\b' LeanMVerify/ --include='*.lean' \
  | grep -vE ':[0-9]+:[[:space:]]*--' \
  | grep -vE ':[0-9]+:[[:space:]]*/-' \
  | grep -vE '`sorry`'
```
This should print **nothing**.

---

## Source-language traceability demos

The `examples/` directory contains real Rust and C source files that
correspond line-by-line to verified Lean IR theorems.

### Additional toolchain prerequisites

The demo smoke-test compiles every `.rs` and `.c` file under stable
`rustc` and `clang`:

* **`rustc`** (Rust 2021 edition, stable channel):
  ```bash
  curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh
  rustc --version    # tested with 1.81+
  ```
* **`clang`** (C11 support):
  ```bash
  # macOS: comes with Xcode Command Line Tools
  xcode-select --install
  # Ubuntu / Debian:
  sudo apt-get install -y clang
  # verify:
  clang --version    # tested with Apple clang 15+ and clang 16+
  ```

These are required only for the `examples/build-demos.sh` smoke
test; the Lean theorems themselves do not need `rustc` or `clang`.

### Run the demo smoke test

```bash
cd examples
./build-demos.sh
```

Expected output ends with `All demos compile.` and no errors.

Each `.rs` / `.c` file has a comment header naming the specific Lean
theorem that verifies its IR encoding. See
[`examples/README.md`](examples/README.md) for the mapping table.

---

## Project layout

```
lean-m-verify/
├── LeanMVerify/                   # Lean 4 source root
│   ├── Memory/                    # Layer 1: memory model
│   │   ├── Basic.lean             #   Ptr, Byte, Block, UBKind, MemResult
│   │   ├── Operations.lean        #   alloc, free, loadBytes, storeBytes, validateAccess
│   │   ├── Encoding.lean          #   encodeNat, decodeNat, encodePtr, decodePtr
│   │   └── Lemmas.lean            #   round-trip theorems
│   ├── SepLogic/                  # Layer 2: separation logic
│   │   ├── Heap.lean              #   Heap = Ptr → Option Byte; disjointness
│   │   ├── Connectives.lean       #   ↦, ∗, -∗, ⌜φ⌝
│   │   ├── Properties.lean        #   algebraic laws
│   │   ├── HoareTriple.lean       #   heap-level Hoare triples
│   │   ├── Examples.lean          #   writeCmd, write_frame
│   │   └── Bridge.lean            #   SepLogic ↔ IR Hoare bridge
│   ├── IR/                        # Layer 3: IR and interpreter
│   │   ├── Syntax.lean            #   Stmt, Expr, Val, State
│   │   └── Semantics.lean         #   fuelled big-step exec, BigStep
│   ├── Analyser/                  # Layer 4: abstract interpretation
│   │   ├── Domain.lean            #   IntAbs, BoolAbs, AbsEnv
│   │   ├── Semantics.lean         #   evalAbsExpr, transferStmt
│   │   ├── Soundness.lean         #   evalAbsExpr_sound, transferStmt_sound
│   │   └── PtrDomain.lean         #   PtrMem extension for store / free certification
│   ├── TheoremProver/             # Layer 5: Hoare logic
│   │   ├── IRHoare.lean           #   IRTriple, structural rules
│   │   ├── WP.lean                #   weakest-precondition + soundness
│   │   ├── SafetyVerifier.lean    #   stmtSafe_no_ub
│   │   └── Examples.lean          #   17 case studies
│   ├── MIR/                       # MIR connector (forward-CFG fragment)
│   │   ├── Syntax.lean            #   MIR AST
│   │   ├── Semantics.lean         #   execBody MIR operational semantics
│   │   ├── Translator.lean        #   MIR → IR translation
│   │   └── Correctness.lean       #   translateFrom_correct
│   ├── MemorySafety.lean          # Named end property; master theorem
│   ├── MemorySafetyExamples.lean  # End-to-end MemorySafe demos
│   ├── BumpAllocator.lean         # Capstone: stateful bump allocator
│   ├── Memcpy.lean                # Capstone: byte-level bulk transfer
│   └── LinkedList.lean            # Capstone: multi-cell read-back
├── examples/                      # Tier-1 source-language demos
│   ├── rust/                      #   7 real .rs files (compile with stable rustc)
│   ├── c/                         #   7 real .c files (compile with stable clang)
│   ├── README.md                  #   traceability table
│   └── build-demos.sh             #   smoke test
├── scripts/
│   └── regenerate-counts.sh       # Single source of truth for paper counts
├── paper-fac/                     # Paper sources (LaTeX) — submission PDF here
├── TIER2_PLAN.md                  # 14-week plan for automated pipeline
├── REPRODUCE.md                   # Detailed reproducibility appendix
├── CITATION.cff                   # Citation metadata
├── LICENSE                        # Apache-2.0
├── lakefile.toml                  # Lake build configuration
└── lean-toolchain                 # Pinned Lean 4.30.0
```

---

## Running individual case studies

Every case study is a `theorem` declaration in a `LeanMVerify/*.lean`
file. To re-check just one case study, build the file that contains
it. For example:

* **Bump allocator** (stateful read-back across multiple operations):
  ```bash
  lake build LeanMVerify.BumpAllocator
  ```
  Theorems: `bumpInit_post`, `bumpAlloc_step`,
  `bump_first_alloc_correct`, `bump_two_alloc_distinct`.

* **memcpy** (byte-level bulk transfer):
  ```bash
  lake build LeanMVerify.Memcpy
  ```
  Theorem: `memcpy4_42_correct`.

* **Multi-cell read-back**:
  ```bash
  lake build LeanMVerify.LinkedList
  ```
  Theorem: `list2_head_read_correct`.

* **Seven-node BST construction**:
  ```bash
  lake build LeanMVerify.TheoremProver
  ```
  Theorem: `bst_correct` (in `TheoremProver/Examples.lean`).

The complete theorem-to-paper mapping is in
[`REPRODUCE.md`](REPRODUCE.md).

---

## Inspecting proofs interactively

For interactive exploration, install a Lean 4 IDE:

* **VS Code**: install the
  [Lean 4 extension](https://marketplace.visualstudio.com/items?itemName=leanprover.lean4),
  then open the project folder. Hover over any theorem name to see
  its type; click "Goal" view to step through the proof.

* **Emacs**:
  [`lean4-mode`](https://github.com/leanprover/lean4-mode) provides
  the same experience.

Lean's server starts automatically when you open a `.lean` file.
First-time elaboration of each file takes a few seconds; subsequent
edits incrementally re-elaborate only the affected expressions.

---

## Troubleshooting

* **`lake: command not found`** — `elan` puts `lake` in
  `~/.elan/bin`. Make sure that directory is on your `PATH`. On
  macOS/Linux, add `source $HOME/.elan/env` to your shell rc file.

* **First build takes hours** — Mathlib is large. On a slow
  connection the first download dominates. Subsequent builds reuse
  the cache.

* **"failed to download Lean 4.30.0"** — the `leanprover/lean4`
  toolchain hosting requires network access during the first build.
  If you are behind a proxy, set `HTTPS_PROXY` before running
  `lake build`.

* **Out-of-memory during build** — Mathlib elaboration peaks at
  around 4 GB RAM. On a machine with less, use `lake build -j 1` to
  serialise the build.

* **Build succeeds but `regenerate-counts.sh` reports non-zero
  `sorry`** — verify you have not added any local edits. The
  pristine artefact has zero `sorry` in proof positions; comment /
  docstring mentions are excluded by the script's filter.

---

## Reading the paper alongside the code

The paper at [`paper-fac/main.pdf`](paper-fac/main.pdf) cites theorem
names directly. To follow along:

* §3 (Memory model) ↔ `LeanMVerify/Memory/Basic.lean`,
  `Operations.lean`, `Lemmas.lean`.
* §4 (Separation logic) ↔ `LeanMVerify/SepLogic/`.
* §5 (IR + interpreter) ↔ `LeanMVerify/IR/`.
* §6 (Abstract interpreter) ↔ `LeanMVerify/Analyser/`.
* §7 (Hoare logic) ↔ `LeanMVerify/TheoremProver/`.
* §8 (MIR connector) ↔ `LeanMVerify/MIR/`.
* §9 (Case studies) ↔ `LeanMVerify/TheoremProver/Examples.lean`,
  `BumpAllocator.lean`, `Memcpy.lean`, `LinkedList.lean`,
  `examples/`.
* §10 (Evaluation) — master theorem in
  `LeanMVerify/MemorySafety.lean`.

---

## Building the paper PDF (optional)

The submission PDF is checked in at
[`paper-fac/main.pdf`](paper-fac/main.pdf).  To rebuild it from
LaTeX source:

```bash
# One-time: install Tectonic (a self-contained LaTeX engine that
# fetches packages on demand).
#   macOS:    brew install tectonic
#   Linux:    cargo install tectonic            # or distro package
#   See https://tectonic-typesetting.github.io/ for other platforms.

cd paper-fac
tectonic main.tex
# → main.pdf
```

Tectonic is preferred over a system TeX installation because it
auto-fetches the exact ACM `acmart` class and required packages on
the first run, with no manual package management.

---

## Citing

If you use LeanMVerify in academic work, see `CITATION.cff` for
preferred citation metadata. The Lean source itself is licensed
under Apache-2.0 (`LICENSE`).

---

## Roadmap

The 14-week plan for an automated `cargo leanverify` /
`clang -emit-llvm` pipeline that closes the loop from real Rust/C
source code to verified Lean IR is documented in
[`TIER2_PLAN.md`](TIER2_PLAN.md).

The present repository is the foundational layer; Tier-2 is a
follow-on artefact contribution.
