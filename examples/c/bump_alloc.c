/* =====================================================================
 *  bump_alloc.c — verified bump allocator (C equivalent of bump_alloc.rs)
 *
 *  Verified by: LeanMVerify/BumpAllocator.lean ::
 *      bumpInit_post, bumpAlloc_step, bump_first_alloc_correct,
 *      bump_two_alloc_distinct
 *
 *  Architecture: a 4-byte control cell stores the current bump offset;
 *  an N-byte data region is handed out one chunk at a time.
 *
 *  IR encoding (per Lean program definitions):
 *
 *      bump_init(N) : 6 IR statements
 *          .alloc "ctrl" (.lit 4)
 *          .alloc "data" (.lit N)
 *          .store (.var "ctrl") (.lit 0) 4
 *
 *      bump_alloc(n) : 3 IR statements
 *          .load "off" (.var "ctrl") 4
 *          .store (.var "ctrl") (.add (.var "off") (.lit n)) 4
 *          .assign "out" (.ptrAdd (.var "data") (.var "off"))
 *
 *  Lean theorems (paraphrased): see bump_alloc.rs for full statements.
 *
 *  Status: hand-translated.  This is the capstone case study for
 *  source-level traceability.
 * ===================================================================== */

#include <stdint.h>
#include <stdlib.h>

typedef struct {
    uint32_t *ctrl;   /* 4-byte control cell holding current offset */
    uint8_t  *data;   /* N-byte data region */
    size_t    cap;
} bump_allocator_t;

/* Initialise: allocate ctrl, data; store 0 at ctrl. */
void bump_init(bump_allocator_t *a, size_t cap) {
    a->ctrl = (uint32_t *)malloc(4);
    a->data = (uint8_t  *)malloc(cap);
    a->cap  = cap;
    *a->ctrl = 0;
}

/* Allocate n bytes; return pointer or NULL on capacity overflow. */
void *bump_alloc(bump_allocator_t *a, size_t n) {
    size_t off = (size_t)(*a->ctrl);
    size_t new_off = off + n;
    if (new_off > a->cap) {
        return NULL;
    }
    *a->ctrl = (uint32_t)new_off;
    return a->data + off;
}
