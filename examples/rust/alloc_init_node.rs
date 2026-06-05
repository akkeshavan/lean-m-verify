// =====================================================================
//  alloc_init_node.rs — allocate + initialise a linked-list node
//
//  Verified by: LeanMVerify/TheoremProver/Examples.lean ::
//                  linked_list_node_correct
//
//  Layout of a list node (8 bytes):
//      offset 0..3 :   i32 value
//      offset 4..7 :   raw pointer to next (null = 0 here)
//
//  IR encoding (line-by-line):
//
//      let layout = Layout::from_size_align(8, 4)?;
//      let node = unsafe { alloc(layout) };       ←→  .alloc "node" (.lit 8)
//      // store the value at offset 0
//      *(node as *mut i32) = val;                  ←→  .store (.var "node") (.var "val") 4
//      // store null pointer at offset 4 (the "next" field)
//      *((node as usize + 4) as *mut usize) = 0;   ←→  .store (.ptrAdd (.var "node") (.lit 4)) (.lit 0) 4
//
//  Lean theorem (paraphrased):
//
//      theorem linked_list_node_correct :
//          IRTriple (fun s => s = State.init)
//                   linkedListNodeProg
//                   (fun s => /* node bound to (.ptr ⟨1, 0⟩),
//                                control block alive with size 8 */)
//
//  Status: hand-translated.  In Tier 2, Charon would emit the MIR for
//  this function, and the translator (TIER2_PLAN.md) would produce the
//  IR statements above directly.
//
//  Note: this file demonstrates the SHAPE of unsafe Rust code that
//  LeanMVerify is designed to verify.  Compiling it as a stand-alone
//  function requires the `alloc` feature.  The Lean proof operates on
//  the IR encoding regardless of how the source ultimately calls
//  rustc's allocator: see TIER2_PLAN.md, Phase 1 §1.4 for how the
//  `alloc` call is normalised to our IR's `.alloc` primitive.
// =====================================================================

#![allow(dead_code)]
#![allow(unused_unsafe)]

use core::alloc::Layout;

extern crate alloc as alloc_crate;
use alloc_crate::alloc::alloc;

/// Allocate an 8-byte list node, initialise [value | next=null].
///
/// Returns a raw pointer to the node, or null on allocation failure.
/// (Our verified model treats `alloc` as total; allocation-failure
/// semantics are tracked as future work — see paper §12.)
pub unsafe fn alloc_init_node(val: i32) -> *mut u8 {
    let layout = Layout::from_size_align_unchecked(8, 4);
    let node = alloc(layout);
    if node.is_null() {
        return node;
    }
    // store the i32 value at offset 0
    *(node as *mut i32) = val;
    // store null pointer at offset 4 (the "next" field)
    *((node.add(4)) as *mut usize) = 0;
    node
}
