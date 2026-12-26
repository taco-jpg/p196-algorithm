import P196.UniformCapGluing.RightPhaseFortyNineFourthFourteenFifthEightCut
import P196.UniformCapGluing.RightPhaseFortyNineFourthFourteenFifthNineCut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.

This original-row composition excludes fourth53=14 under phase49
prefix [8,14,9]. The existing predecessor theorem restricts fifth53
to8 or9. The same-row high48/low49/high50 obstruction excludes8,
and the actual high54 finite-latch obstruction excludes9.
No whole phase49 branch, returning cap or original196 entry is asserted.
-/
namespace N76RightPhaseFortyNineFourthFourteenCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- Both fifth alternatives are impossible in the original fourth14 branch. -/
theorem right228_phase49_fourth53_fourteen_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9) (d53 : coeff (R 53) 3=14) : False := by
  rcases N76RightPhaseFortyNineFourthFourteenFifth.right228_phase49_fourth53_fourteen_fifth_eight_or_nine
        R h hw a49 b49 c49 d53 with
    ⟨_,_,_,_,_,_,casesF⟩
  rcases casesF with eight|nine
  · exact N76RightPhaseFortyNineFourthFourteenFifthEightCut.right228_phase49_fourth53_fourteen_fifth_eight_impossible
        R h hw a49 b49 c49 d53 eight.1
  · exact N76RightPhaseFortyNineFourthFourteenFifthNineCut.right228_phase49_fourth53_fourteen_fifth_nine_impossible
        R h hw a49 b49 c49 d53 nine.1

end N76RightPhaseFortyNineFourthFourteenCut
#print axioms N76RightPhaseFortyNineFourthFourteenCut.right228_phase49_fourth53_fourteen_impossible
