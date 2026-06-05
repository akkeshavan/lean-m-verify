// =====================================================================
//  swap_vars.rs — variable swap via temporary
//
//  Verified by: LeanMVerify/TheoremProver/Examples.lean :: swap_correct
//
//  IR encoding (line-by-line):
//
//      pub fn swap_vars(x: i32, y: i32) -> (i32, i32) {
//          let t = x;     ←→  .assign "t" (.var "x")
//          let x = y;     ←→  .assign "x" (.var "y")
//          let y = t;     ←→  .assign "y" (.var "t")
//          (x, y)         ←→  (postcondition reads s.env.get "x" / "y")
//      }
//
//  Lean theorem (paraphrased):
//
//      theorem swap_correct (a b : Int) :
//          IRTriple (fun s => s.env.get "x" = some (.int a) ∧
//                             s.env.get "y" = some (.int b))
//                   swapStmt
//                   (fun s => s.env.get "x" = some (.int b) ∧
//                             s.env.get "y" = some (.int a))
//
//  Status: hand-translated.
// =====================================================================

#![allow(dead_code)]

pub fn swap_vars(x: i32, y: i32) -> (i32, i32) {
    let t = x;
    let x = y;
    let y = t;
    (x, y)
}
