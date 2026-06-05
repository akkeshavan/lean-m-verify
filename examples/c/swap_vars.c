/* =====================================================================
 *  swap_vars.c — variable swap via temporary (C equivalent)
 *
 *  Verified by: LeanMVerify/TheoremProver/Examples.lean :: swap_correct
 *
 *  IR encoding (line-by-line):
 *
 *      void swap_vars(int *x, int *y) {
 *          int t = *x;     <->  .assign "t" (.var "x")
 *          *x = *y;        <->  .assign "x" (.var "y")
 *          *y = t;         <->  .assign "y" (.var "t")
 *      }
 *
 *  Note: this maps to the IR-level variable swap, not pointer-deref swap;
 *  the latter would require additional load/store IR statements and a
 *  PtrDomain-style precondition.  See bump_alloc.c for a true pointer
 *  example.
 *
 *  Lean theorem (paraphrased):
 *
 *      theorem swap_correct (a b : Int) :
 *          IRTriple (fun s => s.env.get "x" = some (.int a) ∧
 *                             s.env.get "y" = some (.int b))
 *                   swapStmt
 *                   (fun s => s.env.get "x" = some (.int b) ∧
 *                             s.env.get "y" = some (.int a))
 *
 *  Status: hand-translated.
 * ===================================================================== */

void swap_vars(int *x, int *y) {
    int t = *x;
    *x = *y;
    *y = t;
}
