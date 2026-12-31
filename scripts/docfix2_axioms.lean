/-
Phase 5 docfix2 (<internal> 20261130-1810 C1): `#print axioms` of the final theorem and of the two bridge theorems after
the comment-only edit of Goldbach/Statement.lean and Goldbach/StatementBridge.lean.
Usage (from code/lean): lake env lean ../scripts/docfix2_axioms.lean
-/
import Goldbach.Final
import Goldbach.StatementBridge

#print axioms Goldbach.Final.final_theoremA
#print axioms StatementBridge.mainTheorem_holds
#print axioms StatementBridge.corollary_holds
