import P196.Orbit196.NongrowthWindows.NineOneIncoming.IncomingWitness
import P196.Orbit196.NongrowthWindows.NineOneIncoming.PrefixWitness

/-! SOURCE_ONLY_UNCOMPILED. Composition of two separately audited edges.
No earlier proof is recomputed here. No actual196 membership is asserted. -/
namespace P196.Direct196Nongrowth.RelaxedNinePrefixOneTwoIncoming

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Direct196Nongrowth.RelaxedNinePrefixOneIncomingWitness
open P196.Direct196Nongrowth.RelaxedNinePrefixOneWitness

set_option autoImplicit false
set_option Elab.async false

theorem complete_two_incoming_ninth_one_witness :
    Admissible 18 incoming ∧
    carry incoming 18 = 0 ∧
    nextWidth incoming 18 = 18 ∧
    (List.range 18).map (nextColumns incoming 18) = predecessorWord ∧
    Admissible 18 predecessor ∧
    carry predecessor 18 = 0 ∧
    nextWidth predecessor 18 = 18 ∧
    (List.range 18).map (nextColumns predecessor 18) =
      [10,5,12,11,4,9,13,5,1,1,5,13,9,4,11,12,5,10] ∧
    carry (nextColumns predecessor 18) 18 = 1 ∧
    0 < (120312860999999791 : Nat) ∧
    Canonical 120312860999999791 incomingDigits 18 ∧
    (∀ i, i < 18 → columnSum incomingDigits 18 i = incoming i) ∧
    Lychrel196.step 120312860999999791 = 318312860068212812 ∧
    Canonical (Lychrel196.step 120312860999999791) (output incoming) 18 ∧
    0 < (318312860068212812 : Nat) ∧
    Canonical 318312860068212812 inputDigits 18 ∧
    (∀ i, i < 18 → columnSum inputDigits 18 i = predecessor i) ∧
    Lychrel196.step 318312860068212812 = 536525720136426625 ∧
    Canonical (Lychrel196.step 318312860068212812) (output predecessor) 18 := by
  rcases admissible18_incoming_to_ninth_one_predecessor with
    ⟨hAd0, hCarry0, hWidth0, hMap0⟩
  rcases admissible18_ninth_one_image with
    ⟨hAd1, hCarry1, hWidth1, hMap1, hGrowth⟩
  rcases numeric_incoming_to_ninth_one_predecessor with
    ⟨hPositive0, hCanonical0, hColumns0, hStep0, hOutput0⟩
  rcases numeric_ninth_one_image with
    ⟨hPositive1, hCanonical1, hColumns1, hStep1, hOutput1⟩
  exact ⟨hAd0, hCarry0, hWidth0, hMap0, hAd1, hCarry1, hWidth1,
    hMap1, hGrowth, hPositive0, hCanonical0, hColumns0, hStep0, hOutput0,
    hPositive1, hCanonical1, hColumns1, hStep1, hOutput1⟩

#print axioms complete_two_incoming_ninth_one_witness
end P196.Direct196Nongrowth.RelaxedNinePrefixOneTwoIncoming
