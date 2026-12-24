import P196.NeutralNineCap.EightBulkMatchedPredecessorCharge
import P196.NeutralNineCap.EightBulkThirteenMatchedTail
import P196.NeutralNineCap.EightBulkSeventeenMatchedTail

/-! Complete symbolic exclusion of the explicitly matched seven-cell
five-tail family. No bound is imposed on the number of complete bulk
copies, and the two initially free predecessor coefficients are arbitrary. -/
namespace NeutralNineCap.EightBulkMatchedSevenTail

open Agent2Exterior PaperMod11
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation

set_option Elab.async false
set_option maxHeartbeats 2500000

/-- No positive physical return has a root consisting of any number of
whole bulk copies followed by[a,b,9,0,1,1,4]. The case n=0 is included. -/
theorem no_returning_copies_seven_tail
    (k n : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (a b : Nat)
    (hroot : R 0=copies (word 0) n++[a,b,9,0,1,1,4]) : False := by
  have hb := (EightBulkCorrelatedPredecessors.returning_cap_correlated_predecessors
    k R hk h (copies (word 0) n) a b hroot).1
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hb
  rcases hb with h10|h11|h13|h15|h16|h17
  · exact EightBulkMatchedPredecessorCharge.no_returning_copies_correlated_tail
      k n R hk h a b (Or.inl h10) hroot
  · exact EightBulkMatchedPredecessorCharge.no_returning_copies_correlated_tail
      k n R hk h a b (Or.inr (Or.inl h11)) hroot
  · apply EightBulkThirteenMatchedTail.no_returning_copies_thirteen_tail
      k n R hk h a
    simpa only [h13] using hroot
  · apply EightBulkMatchedPredecessorCharge.no_returning_copies_fifteen_tail
      k n R hk h a
    simpa only [h15] using hroot
  · exact EightBulkMatchedPredecessorCharge.no_returning_copies_correlated_tail
      k n R hk h a b (Or.inr (Or.inr h16)) hroot
  · apply EightBulkSeventeenMatchedTail.no_returning_copies_seventeen_tail
      k n R hk h a
    simpa only [h17] using hroot

#print axioms no_returning_copies_seven_tail
end NeutralNineCap.EightBulkMatchedSevenTail
