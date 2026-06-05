/* =====================================================================
 *  alloc_init_node.c — allocate + initialise a linked-list node (C)
 *
 *  Verified by: LeanMVerify/TheoremProver/Examples.lean ::
 *                  linked_list_node_correct
 *
 *  Layout of a list node (8 bytes):
 *      offset 0..3 :   int32 value
 *      offset 4..7 :   pointer to next (null = 0 here)
 *
 *  IR encoding (line-by-line):
 *
 *      void *node = malloc(8);                  <->  .alloc "node" (.lit 8)
 *      *((int32_t*)node) = val;                 <->  .store (.var "node") (.var "val") 4
 *      *((uintptr_t*)((char*)node + 4)) = 0;    <->  .store (.ptrAdd (.var "node")
 *                                                              (.lit 4)) (.lit 0) 4
 *
 *  Lean theorem: linked_list_node_correct (see alloc_init_node.rs for
 *  the paraphrased statement).
 *
 *  Status: hand-translated.  The Lean proof operates on the IR
 *  encoding above; the C source is the SDLC-side artefact that an
 *  automated Tier 2 pipeline (clang -emit-llvm -> Lean translator)
 *  would feed in.  See TIER2_PLAN.md.
 * ===================================================================== */

#include <stdint.h>
#include <stdlib.h>

void *alloc_init_node(int32_t val) {
    void *node = malloc(8);
    if (node == NULL) {
        return node;
    }
    /* store the int32 value at offset 0 */
    *((int32_t *)node) = val;
    /* store null pointer at offset 4 (the "next" field) */
    *((uintptr_t *)((char *)node + 4)) = 0;
    return node;
}
