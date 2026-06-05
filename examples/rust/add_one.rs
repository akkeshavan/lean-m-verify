// =====================================================================
//  add_one.rs — minimal arithmetic demo
//
//  Verified by: LeanMVerify/TheoremProver/Examples.lean :: increment_correct
//
//  IR encoding (line-by-line):
//
//      fn add_one(x: i32) -> i32 {     ←→  (variable "x" : Int already in env)
//          x + 1                        ←→  .assign "x" (.add (.var "x") (.lit 1))
//      }
//
//  Lean theorem statement (paraphrased):
//
//      theorem increment_correct (n : Int) :
//          IRTriple (fun s => s.env.get "x" = some (.int n))
//                   (.assign "x" (.add (.var "x") (.lit 1)))
//                   (fun s => s.env.get "x" = some (.int (n + 1)))
//
//  Status: hand-translated.  Tier 2 automation will derive the
//  IR encoding directly from rustc's MIR via Charon (see TIER2_PLAN.md).
// =====================================================================

#![allow(dead_code)]

pub fn add_one(x: i32) -> i32 {
    x + 1
}
