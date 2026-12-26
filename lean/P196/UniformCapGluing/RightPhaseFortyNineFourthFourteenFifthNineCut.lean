import P196.UniformCapGluing.RightPhaseFortyNineFourthFourteenFifth
import P196.UniformCapGluing.RightPhaseFiftyFourPrefix2699Cut

/-!
SOURCE ONLY, UNCOMPILED, UNSELECTED.

This thin original-row composition excludes the fifth53=9 alternative
under fourth53=14. It uses the already reviewed predecessor restriction
and the separate actual high54 finite-latch adapter. The fifth53=8
alternative remains separate. No independent suffix ports, fixed
width, new finite induction or complete cap exclusion is asserted.
-/
namespace N76RightPhaseFortyNineFourthFourteenFifthNineCut
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RightInteriorCoherence
set_option warningAsError true
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000

/-- The actual fifth53=9 alternative is incompatible with the original rows. -/
theorem right228_phase49_fourth53_fourteen_fifth_nine_impossible
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228,3≤(R p).length)
    (a49 : coeff (R 49) 0=8) (b49 : coeff (R 49) 1=14)
    (c49 : coeff (R 49) 2=9) (d53 : coeff (R 53) 3=14)
    (f53 : coeff (R 53) 4=9) : False := by
  rcases N76RightPhaseFortyNineFourthFourteenFifth.right228_phase49_fourth53_fourteen_fifth_eight_or_nine
        R h hw a49 b49 c49 d53 with
    ⟨_zero53,k54,c54,_c55,hw5,_d52,casesF⟩
  rcases casesF with eight|nine
  · have he : coeff (R 53) 4=8 := eight.1
    omega
  · have hw4 : ∀ p : Fin 228,4≤(R p).length := by
      intro p
      exact Nat.le_trans (by decide : 4≤5) (hw5 p)
    have d54 : coeff (R 54) 3=9 := nine.2.2.1
    have e55 :
        exitCarry ((R 55).drop 4).reverse (tableFrame 55).highIn=1 :=
      nine.2.2.2.2.1
    rcases N76RightPhaseFortyNinePrefix8149One51One53.right228_phase49_prefix8149_actual_carry_strip R h hw a49 b49 c49 with
      ⟨_,_,_,_,_,⟨a54,b54⟩,_,_⟩
    exact N76RightPhaseFiftyFourPrefix2699Cut.right228_phase54_prefix2699_actual_carries_impossible
        R h hw4 a54 b54 c54 d54 k54 e55

end N76RightPhaseFortyNineFourthFourteenFifthNineCut
#print axioms N76RightPhaseFortyNineFourthFourteenFifthNineCut.right228_phase49_fourth53_fourteen_fifth_nine_impossible
