/* =====================================================================
 *  add_one.c — minimal arithmetic demo (C equivalent of add_one.rs)
 *
 *  Verified by: LeanMVerify/TheoremProver/Examples.lean :: increment_correct
 *
 *  IR encoding (line-by-line):
 *
 *      int add_one(int x) {              <->  (variable "x" : Int in env)
 *          return x + 1;                  <->  .assign "x" (.add (.var "x") (.lit 1))
 *      }
 *
 *  Lean theorem (paraphrased):
 *
 *      theorem increment_correct (n : Int) :
 *          IRTriple (fun s => s.env.get "x" = some (.int n))
 *                   (.assign "x" (.add (.var "x") (.lit 1)))
 *                   (fun s => s.env.get "x" = some (.int (n + 1)))
 *
 *  Status: hand-translated.  Tier 2 automation (clang -emit-llvm) is
 *  detailed in TIER2_PLAN.md.
 * ===================================================================== */

int add_one(int x) {
    return x + 1;
}
