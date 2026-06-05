/* =====================================================================
 *  safe_div.c — bounded division (C equivalent of safe_div.rs)
 *
 *  Verified by: LeanMVerify/TheoremProver/Examples.lean :: safeDivStmt_no_ub
 *
 *  IR encoding:
 *
 *      int safe_div(int x) {
 *          // precondition (verified by abstract interpreter):
 *          //   x in [-100, 100]
 *          return x / 2;   <->  .assign "z" (.div (.var "x") (.lit 2))
 *      }
 *
 *  Lean theorem (paraphrased):
 *
 *      theorem safeDivStmt_no_ub (s : State) (n : Int)
 *          (hn : -100 <= n /\ n <= 100)
 *          (hx : s.env.get "x" = some (.int n)) :
 *          forall fuel k, exec fuel s safeDivStmt /= .ub k
 *
 *  Status: hand-translated.
 * ===================================================================== */

int safe_div(int x) {
    /* precondition (verified): -100 <= x <= 100 */
    return x / 2;
}
