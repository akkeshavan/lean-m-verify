// =====================================================================
//  memcpy4.rs — 4-byte memcpy between two heap blocks
//
//  Verified by: LeanMVerify/Memcpy.lean :: memcpy4_42_correct
//
//  IR encoding (line-by-line):
//
//      let src = alloc(4);                ←→ .alloc "src" (.lit 4)
//      let dst = alloc(4);                ←→ .alloc "dst" (.lit 4)
//      *src = 42;                          ←→ .store (.var "src") (.lit 42) 4
//      let v = *src;                       ←→ .load  "v" (.var "src") 4
//      *dst = v;                           ←→ .store (.var "dst") (.var "v") 4
//      let back = *dst;                    ←→ .load  "back" (.var "dst") 4
//      // postcondition: back == 42
//
//  Lean theorem (paraphrased):
//
//      theorem memcpy4_42_correct :
//          IRTriple (fun s => s = State.init)
//                   (memcpy4Prog 42)
//                   (fun s => s.env.get "back" = some (.int 42))
//
//  This is the first case study in the suite to demonstrate byte-level
//  bulk transfer between two DISTINCT heap blocks, using the typed-load
//  round-trip lemma at both the source and the destination.
//
//  Status: hand-translated.  In Tier 2, Charon would emit the MIR
//  directly (see TIER2_PLAN.md).
// =====================================================================

#![allow(dead_code)]

use core::alloc::Layout;

extern crate alloc as alloc_crate;
use alloc_crate::alloc::alloc;

pub unsafe fn memcpy4_42() -> i32 {
    let layout = Layout::from_size_align_unchecked(4, 4);
    let src = alloc(layout) as *mut i32;
    let dst = alloc(layout) as *mut i32;
    *src = 42;
    let v = *src;
    *dst = v;
    *dst
}
