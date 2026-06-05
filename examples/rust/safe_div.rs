// =====================================================================
//  safe_div.rs — bounded division (divisor is a known non-zero literal)
//
//  Verified by: LeanMVerify/TheoremProver/Examples.lean :: safeDivStmt_no_ub
//
//  IR encoding (line-by-line):
//
//      pub fn safe_div(x: i32) -> i32 {
//          // precondition (verified by abstract interpreter):
//          //   x ∈ [-100, 100]
//          x / 2     ←→  .assign "z" (.div (.var "x") (.lit 2))
//      }
//
//  Lean theorem (paraphrased):
//
//      theorem safeDivStmt_no_ub (s : State) (n : Int)
//          (hn : -100 ≤ n ∧ n ≤ 100)
//          (hx : s.env.get "x" = some (.int n)) :
//          ∀ fuel k, exec fuel s safeDivStmt ≠ .ub k
//
//  The proof is by abstract interpretation:
//  - Abstract env: "x" mapped to interval [-100, 100].
//  - Divisor (.lit 2) is concretely 2; 0 ∉ [2, 2].
//  - stmtSafe certifies UB-freedom; stmtSafe_no_ub lifts the certificate
//    to a Hoare-level no-UB theorem.
//
//  Status: hand-translated.  The bound [-100, 100] is the abstract
//  precondition; in a real SDLC this would be an annotation a developer
//  attaches to the function (e.g. via a Rust attribute or a sidecar
//  spec file).
// =====================================================================

#![allow(dead_code)]

pub fn safe_div(x: i32) -> i32 {
    // SAFETY (verified): caller guarantees -100 <= x <= 100.
    x / 2
}
