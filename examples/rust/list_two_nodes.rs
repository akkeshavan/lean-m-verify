// =====================================================================
//  list_two_nodes.rs — 2-cell heap with multi-block read-back
//
//  Verified by: LeanMVerify/LinkedList.lean :: list2_head_read_correct
//
//  This file is the source-language counterpart to the smallest
//  multi-cell read-back proof in the suite.  It allocates two heap
//  cells, stores distinct values in each, and reads the second cell's
//  value back.
//
//  IR encoding (line-by-line):
//
//      let n1 = alloc(8);                  ←→ .alloc "n1" (.lit 8)
//      let n2 = alloc(8);                  ←→ .alloc "n2" (.lit 8)
//      *(n1 as *mut i32) = 10;             ←→ .store (.var "n1") (.lit 10) 4
//      *(n2 as *mut i32) = 20;             ←→ .store (.var "n2") (.lit 20) 4
//      let v0 = *(n2 as *mut i32);         ←→ .load  "v0" (.var "n2") 4
//      // postcondition: v0 == 20
//
//  Why this matters:
//  --- The bump allocator (LeanMVerify/BumpAllocator.lean) showed
//      read-back of a single cell across two operations on the SAME
//      cell.  This program demonstrates read-back at the SECOND cell
//      after a prior store at a DIFFERENT cell, which is the property
//      a real linked-list traversal needs.
//  --- The full 11-statement two-node build-and-traverse program
//      (`listBuildAndTraverse` in LinkedList.lean) defines the
//      complete pointer-chase pattern; proving correctness of the
//      tail read after pointer chase requires an additional
//      same-block-different-offset memory lemma which is a
//      straightforward (~30-line) Lean extension scheduled as future
//      work.
// =====================================================================

#![allow(dead_code)]

use core::alloc::Layout;

extern crate alloc as alloc_crate;
use alloc_crate::alloc::alloc;

pub unsafe fn list_two_nodes_head_value() -> i32 {
    let layout = Layout::from_size_align_unchecked(8, 4);
    let n1 = alloc(layout) as *mut i32;
    let n2 = alloc(layout) as *mut i32;
    *n1 = 10;
    *n2 = 20;
    *n2  // read the head value back
}
