/* =====================================================================
 *  memcpy4.c — 4-byte memcpy between two heap blocks (C equivalent)
 *
 *  Verified by: LeanMVerify/Memcpy.lean :: memcpy4_42_correct
 *
 *  IR encoding:
 *
 *      int32_t *src = malloc(4);            <-> .alloc "src" (.lit 4)
 *      int32_t *dst = malloc(4);            <-> .alloc "dst" (.lit 4)
 *      *src = 42;                            <-> .store (.var "src") (.lit 42) 4
 *      int32_t v = *src;                     <-> .load  "v" (.var "src") 4
 *      *dst = v;                             <-> .store (.var "dst") (.var "v") 4
 *      int32_t back = *dst;                  <-> .load  "back" (.var "dst") 4
 *      // postcondition: back == 42
 *
 *  Lean theorem (paraphrased): see memcpy4.rs.
 *
 *  Status: hand-translated.
 * ===================================================================== */

#include <stdint.h>
#include <stdlib.h>

int32_t memcpy4_42(void) {
    int32_t *src = (int32_t *)malloc(4);
    int32_t *dst = (int32_t *)malloc(4);
    *src = 42;
    int32_t v = *src;
    *dst = v;
    return *dst;
}
