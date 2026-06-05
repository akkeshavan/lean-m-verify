# LeanMVerify — Source-Language Examples (Tier 1)

This directory contains real Rust and C source files that map
line-by-line to the IR-level theorems verified in
`LeanMVerify/TheoremProver/Examples.lean` and
`LeanMVerify/BumpAllocator.lean`.

## Status: Tier 1 (proof-of-concept for a future pipeline)

The translation from source to IR is currently **manual** but
**documented**: every source file carries a comment block showing the
corresponding IR statements line-by-line, plus a reference to the
exact Lean theorem that verifies it.  The Lean theorem operates on
the IR encoding; the source file is the SDLC-side artefact that an
automated pipeline (Tier 2) would feed in.

The full plan for Tier 2 — `cargo leanverify` and an analogous C
front-end driven by `clang -emit-llvm` — is in
[`TIER2_PLAN.md`](../TIER2_PLAN.md) at the repository root.

## Demos

| # | Rust source                       | C source                       | Verified by (Lean) |
|---|-----------------------------------|--------------------------------|--------------------|
| 1 | `rust/add_one.rs`                 | `c/add_one.c`                  | `increment_correct` |
| 2 | `rust/swap_vars.rs`               | `c/swap_vars.c`                | `swap_correct` |
| 3 | `rust/safe_div.rs`                | `c/safe_div.c`                 | `safeDivStmt_no_ub` |
| 4 | `rust/alloc_init_node.rs`         | `c/alloc_init_node.c`          | `linked_list_node_correct` |
| 5 | `rust/bump_alloc.rs`              | `c/bump_alloc.c`               | `bumpInit_post`, `bumpAlloc_step`, `bump_first_alloc_correct`, `bump_two_alloc_distinct` |
| 6 | `rust/memcpy4.rs`                 | `c/memcpy4.c`                  | `memcpy4_42_correct` |
| 7 | `rust/list_two_nodes.rs`          | `c/list_two_nodes.c`           | `list2_head_read_correct` |

## Verifying the source files compile

```bash
./build-demos.sh
```

This compiles every Rust source under `rustc` (stable, edition 2021)
and every C source under `clang` (C11).  A clean exit status indicates
that all demo source files are well-formed; the Lean theorems above
verify the *semantic* correctness of the corresponding IR encodings.

## Verifying the Lean theorems

```bash
lake build LeanMVerify.TheoremProver
lake build LeanMVerify.BumpAllocator
```

Both build sorry-free.  The full proof artefacts are at:
- `LeanMVerify/TheoremProver/Examples.lean`
- `LeanMVerify/BumpAllocator.lean`
