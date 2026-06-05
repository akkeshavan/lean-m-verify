// =====================================================================
//  bump_alloc.rs — verified bump allocator (capstone demo)
//
//  Verified by: LeanMVerify/BumpAllocator.lean ::
//      bumpInit_post, bumpAlloc_step, bump_first_alloc_correct,
//      bump_two_alloc_distinct
//
//  Architecture: a 4-byte control cell stores the current bump offset;
//  an N-byte data region is handed out one chunk at a time.  Each
//  allocation reads the current offset, writes back offset + n, and
//  returns (data + old_offset) to the caller.
//
//  IR encoding (per Lean program definitions):
//
//      bump_init(N) : 6 IR statements
//          .alloc "ctrl" (.lit 4)
//          .alloc "data" (.lit N)
//          .store (.var "ctrl") (.lit 0) 4
//
//      bump_alloc(n) : 3 IR statements
//          .load "off" (.var "ctrl") 4
//          .store (.var "ctrl") (.add (.var "off") (.lit n)) 4
//          .assign "out" (.ptrAdd (.var "data") (.var "off"))
//
//  Lean theorems (paraphrased):
//
//      theorem bumpInit_post :
//          IRTriple (fun s => s = State.init)
//                   (bumpInitProg 16)
//                   (fun s => /* ctrl alive, data alive,
//                                control cell holds 0 (round-trip) */)
//
//      theorem bumpAlloc_step (n : Int) (cur : Nat) :
//          IRTriple
//            /* pre: control cell holds cur */
//            (bumpAllocProg n)
//            /* post: out = data + cur ; control cell holds cur + n */
//
//      theorem bump_two_alloc_distinct :   /* the capstone */
//          IRTriple (fun s => s = State.init)
//                   (.seq (bumpInitProg 16)
//                         (.seq (bumpAllocProg 4) (bumpAllocProg 4)))
//                   (fun s => /* out = (block 2, offset 4),
//                                control cell holds 8 */)
//
//  The two-allocation theorem is the first stateful read-back proof in
//  the suite: the second bumpAlloc reads the offset that the first
//  one wrote, via the loadNat_storeNat_same round-trip lemma.
//
//  Status: hand-translated.  This is the principal capstone case study
//  for source-level traceability.  Tier 2 (TIER2_PLAN.md) automates
//  the source -> IR step.
// =====================================================================

#![allow(dead_code)]

use core::alloc::Layout;

extern crate alloc as alloc_crate;
use alloc_crate::alloc::alloc;

pub struct BumpAllocator {
    ctrl: *mut u32,  // 4-byte cell holding the current bump offset
    data: *mut u8,   // N-byte data region
    cap: usize,      // capacity
}

impl BumpAllocator {
    /// Initialise: allocate a 4-byte control cell and an N-byte data region.
    /// Returns a fully-initialised allocator with current offset 0.
    pub unsafe fn new(cap: usize) -> Self {
        let ctrl_layout = Layout::from_size_align_unchecked(4, 4);
        let data_layout = Layout::from_size_align_unchecked(cap, 4);
        let ctrl = alloc(ctrl_layout) as *mut u32;
        let data = alloc(data_layout);
        *ctrl = 0;                       // store 0 at the control cell
        BumpAllocator { ctrl, data, cap }
    }

    /// Allocate `n` bytes.  Returns a pointer into the data region, or
    /// null if the request would overflow the capacity.
    ///
    /// SAFETY (verified in Lean): the precondition `cur + n < 2^32` is
    /// the bound that the bumpAlloc_step theorem requires (see
    /// LeanMVerify/BumpAllocator.lean).  Capacity overflow returns
    /// null in this source code, but our Lean model does not yet model
    /// allocation failure; that is identified as future work.
    pub unsafe fn alloc(&mut self, n: usize) -> *mut u8 {
        let off = *self.ctrl as usize;
        let new_off = off + n;
        if new_off > self.cap {
            return core::ptr::null_mut();
        }
        *self.ctrl = new_off as u32;
        self.data.add(off)
    }
}
