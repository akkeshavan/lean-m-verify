# LeanMVerify — Project Memory

## Project Identity

LeanMVerify is a Lean 4 foundational verification stack for a
restricted sequential unsafe pointer IR.

* **Target venue**: Indian Journal of Computer Science (IJCS).
  Previously attempted: JAR (desk-rejected), FAC, TOPLAS.
* **Current title**: *"LeanMVerify: A Lean 4 Foundation for
  Memory-Safe Reasoning over Unsafe Pointer IR"*.
* **Submission status**: IJCS submission in preparation.
  Git tag: `v1.0-ijcs`. Zenodo DOI: pending (see *Open Items*).

## Current artefact state (canonical)

Always regenerate via `./scripts/regenerate-counts.sh`. As of the
most recent commit on `main`:

| Metric                              | Value                       |
|-------------------------------------|-----------------------------|
| Lean source files                   | 37                          |
| Total LOC                           | 9,489                       |
| Named theorems / lemmas             | 207                         |
| `sorry` / `admit` (proof positions) | **0** (admit-free)          |
| Case studies (IR-level)             | 17                          |
| Tier-1 source-language demos        | 7 Rust + 7 C = 14 files     |
| `MemorySafe` end-to-end demos       | 5                           |
| Lean toolchain                      | 4.30.0 (pinned)             |
| Mathlib                             | via Reservoir               |
| License                             | Apache-2.0                  |

## Working directory

**Do NOT hard-code the working directory.** This file is intended to
be portable across machines. The project root is wherever the git
checkout lives. The build is fully self-contained via
`lake-manifest.json` + `lean-toolchain`.

The earlier version of this file recorded an absolute path. Ignore
it on any machine other than the original author's MacBook.

## Continuing on another machine

The user has indicated they want to continue this work on a second
machine. Setup steps (all documented in `README.md`):

1. **Install `elan`** (Lean toolchain manager):
   ```
   curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh
   source $HOME/.elan/env
   ```
2. **Clone the repo** to any directory.
3. **Build the core**: `lake build LeanMVerify` (first build is
   5–15 minutes; downloads Mathlib).
4. **Verify admit-free**: `./scripts/regenerate-counts.sh` — expect
   the "37 files, 9,489 lines, 207 named theorems, 0 sorry" line.
5. **(Optional) build upper phases**: see the README full-build
   command list (Analyser, TheoremProver, MIR, MemorySafety,
   BumpAllocator, Memcpy, LinkedList, MemorySafetyExamples,
   SepLogic.Bridge, Analyser.PtrDomain).
6. **(Optional) install `rustc` + `clang`** if you want to re-run the
   Tier-1 source-language smoke test: `cd examples && ./build-demos.sh`.
7. **(Optional) install `tectonic`** if you want to rebuild the paper
   PDF: `cd paper-fac && tectonic main.tex`.

**Tested platform**: macOS (Apple Silicon, arm64) only.
Linux/Windows portability is expected via the pinned toolchain but
not independently verified by the author.

## Build system

* Lean v4.30.0, Lake v5.0.0 (pinned by `lean-toolchain`).
* Mathlib via Reservoir (`[[require]] name = "mathlib"` in
  `lakefile.toml`).
* `lake build LeanMVerify` builds the Memory / SepLogic / IR core
  only (~3 min clean / <10s incremental). The core deliberately
  excludes Mathlib.Tactic which is heavy.
* Upper phases (Analyser, TheoremProver, MIR, MemorySafety,
  capstones) require Mathlib.Tactic. Build each as its own Lake
  target.
* CI workflow at `.github/workflows/verify.yml` kernel-checks every
  target on push (untested in CI because no public remote is wired
  yet).

## Repository layout (current)

```
lean-m-verify/
├── LeanMVerify/                   # Lean 4 source root
│   ├── Memory/                    # Layer 1
│   │   ├── Basic.lean             #   Ptr, Byte, Block, UBKind, MemResult
│   │   ├── Operations.lean        #   alloc, free, loadBytes, storeBytes
│   │   ├── Encoding.lean          #   encodeNat, decodeNat, encode/decodePtr
│   │   └── Lemmas.lean            #   round-trip + diff-block theorems
│   ├── SepLogic/                  # Layer 2
│   │   ├── Heap.lean              #   Heap = Ptr → Option Byte
│   │   ├── Connectives.lean       #   ↦, ∗, -∗, ⌜φ⌝
│   │   ├── Properties.lean        #   algebraic laws
│   │   ├── HoareTriple.lean       #   heap-level Hoare triples
│   │   ├── Examples.lean          #   writeCmd, write_frame
│   │   └── Bridge.lean            #   SepLogic ↔ IR Hoare (precondition-only)
│   ├── IR/                        # Layer 3
│   │   ├── Syntax.lean            #   Stmt, Expr, Val, State
│   │   └── Semantics.lean         #   fuelled exec, BigStep
│   ├── Analyser/                  # Layer 4
│   │   ├── Domain.lean            #   IntAbs, BoolAbs, AbsEnv
│   │   ├── Semantics.lean         #   evalAbsExpr, transferStmt
│   │   ├── Soundness.lean         #   evalAbsExpr_sound, transferStmt_sound
│   │   └── PtrDomain.lean         #   PtrMem + transferStmtPtr soundness (assign/alloc/store/free/seq)
│   ├── TheoremProver/             # Layer 5
│   │   ├── IRHoare.lean           #   IRTriple, structural rules
│   │   ├── WP.lean                #   wp + soundness
│   │   ├── SafetyVerifier.lean    #   stmtSafe_no_ub
│   │   └── Examples.lean          #   17 IR-level case studies
│   ├── MIR/                       # MIR connector
│   │   ├── Syntax.lean
│   │   ├── Semantics.lean         #   execBody
│   │   ├── Translator.lean        #   MIR → IR
│   │   └── Correctness.lean       #   translateFrom_correct (forward-CFG)
│   ├── MemorySafety.lean          # Named end property + master theorem
│   ├── MemorySafetyExamples.lean  # 5 end-to-end demos
│   ├── BumpAllocator.lean         # Capstone: stateful read-back
│   ├── Memcpy.lean                # Capstone: byte-level bulk transfer
│   └── LinkedList.lean            # Capstone: 2-cell read-back +
│                                  #          (program defs only) listBuildAndTraverse
├── examples/                      # Tier-1 source demos
│   ├── rust/   (7 .rs files)      #   add_one, swap_vars, safe_div,
│   ├── c/      (7 .c files)       #     alloc_init_node, bump_alloc,
│   ├── README.md                  #     memcpy4, list_two_nodes
│   └── build-demos.sh             # smoke test under stable rustc/clang
├── scripts/
│   └── regenerate-counts.sh       # SINGLE SOURCE OF TRUTH for paper counts
├── paper-fac/                     # LaTeX sources + main.pdf
├── .github/workflows/verify.yml   # CI (kernel-check + zero-sorry assertion)
├── TIER2_PLAN.md                  # 14-week pipeline roadmap
├── REPRODUCE.md                   # Detailed reproducibility appendix
├── README.md                      # Third-party setup guide
├── CITATION.cff                   # Citation metadata (DOI placeholder)
├── LICENSE                        # Apache-2.0
├── lakefile.toml
└── lean-toolchain                 # pinned: leanprover/lean4:v4.30.0
```

## What's done (compressed history)

The artefact was built up over multiple sprints, then refined across
~10 rounds of reviewer feedback. Headline outcomes:

* **Admit-free**: all originally admitted lemmas have been
  discharged, including the long-resident `decodeNat_encodeNat`
  (radix-256 round-trip).
* **MIR connector**: `translateFrom_correct` now covers
  `return_`, `unreachable`, forward `goto`, `assert_`, `call`
  (modelled as `setLocal dest 0`), and single-arm `switchInt`.
  General multi-arm `switchInt` and back edges are out of scope.
* **PtrDomain**: full transfer-function soundness for
  assign / alloc / store / free / seq under `Memory.WellFormed` +
  `PtrMem.NonAliasing`.
* **End-to-end target**: `MemorySafe` named predicate +
  `MemorySafe_of_stmtSafe`, `MemorySafe_of_PtrMem_*`,
  `MemorySafe_seq`, `MemorySafe_ite` bridges. Master theorem stated
  in §10 and previewed in §1.6.
* **Stateful capstones**:
  - `BumpAllocator.lean`: 4 sorry-free theorems incl.
    `bump_two_alloc_distinct` (two consecutive allocs through
    typed-load round-trip).
  - `Memcpy.lean`: `memcpy4_42_correct` (byte-level bulk transfer
    between distinct heap blocks).
  - `LinkedList.lean`: `list2_head_read_correct` (2-cell read-back
    after prior store at different block).
* **New Memory lemma**: `loadBytes_storeBytes_diff_block` (different
  blocks preserved across `storeBytes`).
* **Tier-1 source-language POC**: 7 `.rs` + 7 `.c` files in
  `examples/`, each line-by-line traceable to a verified Lean
  theorem. `examples/build-demos.sh` smoke-tests under stable
  `rustc` + `clang`.
* **Paper**: retitled, manuscript-mode + anonymized, all counts
  regenerated by `scripts/regenerate-counts.sh`, ~10 reviewer rounds
  addressed including:
  - Limitations of MIR translation subsection
  - Coverage matrix table
  - Trust base subsection (proof-checker vs certificate-production)
  - SepLogic forward-bridge hurdles paragraph
  - Memory-model comparison vs CompCertS / VIP / LLVM
  - Threats to validity / false-assurance risk table
  - Integer-to-pointer cast scope discussion
  - Related-work expanded: Aeneas, Flux, Verus, Crux-MIR, Mendel,
    Foundational VeriFast, Omnisemantics, Mezzo, Obsidian, Lean4Lean,
    PBLean, Gillian-Rust, manifest security
  - Future-work mentions cut 67% (48 → 16)
  - Comparison tables rewritten as descriptive (not ✓/×)
  - All non-archival refs explicitly labeled in `references.bib`

## What's NOT validated (deliberate scope)

Documented openly in §10 *Threats to Validity*:

* Allocation is total (no allocation-failure model).
* Arithmetic is mathematical $\mathbb{Z}$; `integerOverflow`
  constructor is defined but inactive.
* `aliasingViolation` and `misaligned` constructors defined but
  inactive (no TBAA / alignment metadata).
* SepLogic–IR bridge is preconditions-only.
* `.intToPtr` evaluation is **deliberately unsupported** by the IR
  semantics (provenance-discipline restriction inherited from
  CompCert-family memory models). See `LinkedList.lean` doc-block.
* MIR back edges → `Stmt.skip`; loops modelled as zero-trip; loop
  verification goes through IR `while_spec` instead.
* Largest IR-level case study: 28 statements (BST). No
  thousand-LOC programs.

## Open items

Track-worthy items the next session may want to pick up:

1. **Zenodo DOI**: tag `v1.0-ijcs` exists on GitHub. Next steps:
   (a) go to zenodo.org/account/settings/github and enable the repo,
   (b) create a GitHub Release from `v1.0-ijcs`,
   (c) Zenodo auto-archives and mints a DOI,
   (d) replace `zenodo.XXXXXXX` in `CITATION.cff` and in the Word
       submission (`paper-ijcs/LeanMVerify_IJCS.docx`).

2. **IJCS submission**: Word document is at `paper-ijcs/LeanMVerify_IJCS.docx`
   (gitignored, local only). Submit via the IJCS online system at
   https://www.indianjournalofcomputerscience.com/. Required: valid
   email, phone number, signed Author Disclosure Form on acceptance.
   No submission fee.

3. **Linked-list traversal full proof** (out of scope for this paper
   submission, but worth noting): the `LinkedList.lean` file
   contains a 11-statement `listBuildAndTraverse` program definition
   that compiles, but the full pointer-chasing correctness proof is
   not implemented — it would require a
   `loadBytes_storeBytes_same_block_diff_offset` lemma we don't yet
   have. Alternative pointer-chasing patterns through `intToPtr`
   are blocked by design (see "What's NOT validated" above).

4. **Tier-2 pipeline**: a 14-week roadmap to `cargo leanverify` is in
   `TIER2_PLAN.md`. Untouched as code; the doc is the deliverable.

## Critical Lean 4.30 gotchas (preserve verbatim — useful for future sessions)

### Option precedence
`a <|> b = none` parses as `a <|> (b = none)` — MUST write `(a <|> b) = none`

### Membership class (Lean 4.30)
`class Membership (α) (γ) where mem : γ → α → Prop` — REVERSED from intuition.
`p ∈ h` = `Membership.mem h p`. Instance: `⟨fun h p => Heap.mem p h⟩`.

### `ext` tactic
`ext p` applies ALL extensionality lemmas including `Option.ext` — use
`funext p` instead for `Heap` equality proofs.

### `⦃⦄` brackets
`⦃` (U+2983) is a Lean 4 binder token for semi-implicit args —
cannot be used in notations.

### Notation with `{ }`
`{ }` in notation strings causes "invalid atom". Use different
delimiters.

### Finmap API
`Finmap.lookup_insert_of_ne` has different arg order in Mathlib —
double-check arguments when applying.

### Nested struct literals in `have` type annotations
`have h : f { outer with field := stuff { inner with ... } } = ...`
causes a parser error. Fix: `set updBlk := { inner with ... }`
before the `have` to name the inner block.

### `simp only [hUpdBlk_def]` doesn't reduce struct field access
After `set updBlk := { blk with bytes := f }`,
`simp only [hUpdBlk_def]` rewrites `updBlk` to the struct literal
but doesn't further reduce `.bytes`. Fix: add a helper
`have hUpdBlk_bytes : updBlk.bytes = f := rfl`.

### `MemResult.bind_ok` in `Memory/Lemmas.lean`
The simp lemma is `private` in `TheoremProver/Examples.lean`. To
use it in `Memory/Lemmas.lean`, add a local
`@[simp] private theorem mr_bind_ok` at the top of the namespace.

### Key stdlib lemmas
- `String.append_right_inj (s) : s ++ t₁ = s ++ t₂ ↔ t₁ = t₂`
- `Nat.toString_eq_repr {n} : toString n = n.repr` — `@[simp]`
- `Nat.repr_injective {m n} : m.repr = n.repr → m = n`
- `Nat.repr_inj {m n} : m.repr = n.repr ↔ m = n` — `@[simp]`

### `MemResult.throw` in simp
`def throw k := .ub k` is not `@[simp]`. After reductions leave
`throw k = ub k`, add `MemResult.throw` to the simp set.

### `unfold validateAccess` vs `simp only [validateAccess]`
`simp only [validateAccess]` often fails to reduce the match on
`m.blocks.lookup`. Use
`unfold validateAccess; rw [if_neg hblock, hlookup]; simp [...]`
instead.

### `disjoint_comm` name clash
Mathlib defines `_root_.disjoint_comm` as an iff. Always use the
local `Heap.disjoint_comm`.

### Namespace vs Type collision
`Memory.Memory` causes "Unknown identifier" when
`open LeanMVerify.Memory`. After opening, `Memory` IS the type.

### `mutual def` + `simp`/`show`/`rfl`
`transferStmt` / `fixpointWhile` are in a `mutual` block.
`show` / `rfl` / `exact h` by def eq don't work for their equations.
Use `unfold transferStmt` or `simp only [transferStmt]` to reduce
cases.

### `VarEnv.set` unfolding
`simp only [VarEnv.set] at h` says "simp made no progress". Use
`have h' : (if y = x then some v else env y) = ... := h` —
definitional equality holds.

### `exec` definitional reduction
`def exec : Nat → State → Stmt → Outcome` does NOT reduce by `rfl`.
Use `simp [exec]` for exec reduction lemmas.

### `UBKind` constructors
Most take arguments: `outOfBounds : BlockId → Offset → UBKind`;
`nullDeref : UBKind` and `divisionByZero : UBKind` are nullary.

### `convert hexec using N <;> rfl` pattern
The standard pattern for reducing a deeply-nested `exec` match to
a clean `liftMR` chain. `N` correlates with statement count
(`store_load_correct` uses 4 for 3 statements; `memcpy4_42_correct`
uses 8 for 6 statements). When unification fails, the LHS is
probably not literally definitionally equal to the RHS — usually
because of a `let`-binding mismatch or because an `evalExpr` step
hasn't reduced. Try simp with extra `MemResult.bind_ok`/`_ub`/`_err`
lemmas first.

### `.intToPtr` always errors
`evalExpr env (.intToPtr _) = .err "intToPtr: requires provenance
(unsupported)"`. Any program containing `.intToPtr` will trivially
fail to execute. This is intentional (provenance discipline). Use
`.var` lookup or `.ptrAdd` arithmetic for pointer indirection
instead.

## Key definitions

* `Heap = Ptr → Option Byte` (shallow embedding)
* `HProp = Heap → Prop`
* `HoareTriple P c Q = ∀ h h', P h → c h = some h' → Q h'`
* `Command = Heap → Option Heap`
* `exec : Nat → State → Stmt → Outcome` (fuel-based, pattern matches
  on all 3 args)
* `MemorySafe P stmt = ∀ s n k, P s → k ∈ UBKind.isMemory →
  exec n s stmt ≠ .ub k`

## Process tips for the next session

* **Always regenerate counts before quoting numbers** in the paper.
  Live counts can shift with edits; the paper must stay consistent.
* **Don't add `sorry` to fix proof issues.** The artefact's
  admit-free status is a load-bearing claim. If a proof is brittle,
  reshape it (e.g., the linked-list pointer-chase example was
  reverted to a working subset rather than left with `sorry`).
* **The `convert ... using N <;> rfl` pattern is the standard way to
  align exec-derived hypotheses with pre-shaped `liftMR` chains.**
  When it fails, the cause is almost always definitional inequality
  on a `let`-bound term or an unreduced `evalExpr`.
* **Paper counts are committed.** Don't bikeshed about file/LOC
  numbers; trust `scripts/regenerate-counts.sh`.
* **Reviewer rounds are diminishing-returns.** After ~10 rounds the
  paper is at the limit of self-review value. Further improvements
  require either real engineering (Tier 2, additional capstones) or
  real editorial feedback.

## Most recent commit

* `03a3049` — "Major revision pass: TOPLAS submission readiness"
  (52 files changed, +8,212 / -637)
