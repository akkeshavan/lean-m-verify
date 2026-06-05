/* =====================================================================
 *  list_two_nodes.c — 2-cell heap with multi-block read-back (C)
 *
 *  Verified by: LeanMVerify/LinkedList.lean :: list2_head_read_correct
 *
 *  IR encoding (line-by-line):
 *
 *      int32_t *n1 = malloc(8);             <-> .alloc "n1" (.lit 8)
 *      int32_t *n2 = malloc(8);             <-> .alloc "n2" (.lit 8)
 *      *n1 = 10;                             <-> .store (.var "n1") (.lit 10) 4
 *      *n2 = 20;                             <-> .store (.var "n2") (.lit 20) 4
 *      int32_t v0 = *n2;                     <-> .load  "v0" (.var "n2") 4
 *      // postcondition: v0 == 20
 *
 *  Lean theorem (paraphrased): see list_two_nodes.rs.
 *
 *  Status: hand-translated.  The full 11-statement build-and-traverse
 *  pattern with pointer chasing is defined in LinkedList.lean
 *  (`listBuildAndTraverse`); proving correctness of the tail read
 *  requires an additional same-block-different-offset memory lemma
 *  scheduled as future work.
 * ===================================================================== */

#include <stdint.h>
#include <stdlib.h>

int32_t list_two_nodes_head_value(void) {
    int32_t *n1 = (int32_t *)malloc(8);
    int32_t *n2 = (int32_t *)malloc(8);
    *n1 = 10;
    *n2 = 20;
    return *n2;  /* read the head value back */
}
