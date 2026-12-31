import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFiftyThreeEighteenLateChain
import P196.UniformCapLeftTailDynamics.RootEightPhaseSixtyOneHeadNineExclusion

/-! The complete SAME-Q eighteen chain meets the original phase61--65
head-nine exclusion. Every returning-cap and trace premise is retained.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open PhaseFortyThreeSevenEightLeadingSources
open PhaseFortyThreeThreeSixtySources PhaseFortyThreeTwoSixty
open B581PhaseFiftyThreeEighteenLateChain PhaseSixtyOneHeadNineExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFiftyThreeEighteenExclusion

theorem phase53_eighteen_word_impossible
    (Q : Nat → List Nat) (R : List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hLeading : SevenEightLeadingTrace Q)
    (hSixty : ThreeSixtySourceTrace Q)
    (hLater : FiftySixSixtyTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q)
    (h53 : Q 53=[9,5,18]++R) : False := by
  obtain ⟨C,D,E,F,K,hR,hData⟩ :=
    phase53_eighteen_late_chain Q R hLeading hSixty hLater hHeads h53
  have hHead : (Q 61).headD 0=9 := by
    simp only [hData.phase61,List.cons_append,List.nil_append,List.headD_cons]
  exact phase61_head_nine_impossible Q h hHead

theorem phase53_third_ne_eighteen
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hLeading : SevenEightLeadingTrace Q)
    (hSixty : ThreeSixtySourceTrace Q)
    (hLater : FiftySixSixtyTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q) :
    (Q 53).tail.tail.headD 0≠18 := by
  intro hThird
  have hLeadingKeep := hLeading
  obtain ⟨r,x,T,B,U,F,V,h49,h50,h51,h52,h53,hRest⟩ := hLeading
  have hV18 : V.headD 0=18 := by
    simpa only [h53,List.tail_cons] using hThird
  have hVne : V≠[] := by
    intro hNil
    simp only [hNil,List.headD_nil] at hV18
    omega
  obtain ⟨v,R,hVWord⟩ := List.exists_cons_of_ne_nil hVne
  have hv : v=18 := by
    simpa only [hVWord,List.headD_cons] using hV18
  have hWord : Q 53=[9,5,18]++R := by
    simpa only [hVWord,hv,List.cons_append,List.nil_append] using h53
  exact phase53_eighteen_word_impossible Q R h hLeadingKeep hSixty hLater hHeads hWord

theorem phase53_third_eq_seventeen_of_high_cases
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hLeading : SevenEightLeadingTrace Q)
    (hSixty : ThreeSixtySourceTrace Q)
    (hLater : FiftySixSixtyTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q)
    (hCases : (Q 53).tail.tail.headD 0=17 ∨
      (Q 53).tail.tail.headD 0=18) :
    (Q 53).tail.tail.headD 0=17 := by
  rcases hCases with hSeventeen | hEighteen
  · exact hSeventeen
  · exact False.elim ((phase53_third_ne_eighteen Q h
      hLeading hSixty hLater hHeads) hEighteen)

end PhaseFiftyThreeEighteenExclusion
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.PhaseFiftyThreeEighteenExclusion.phase53_eighteen_word_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFiftyThreeEighteenExclusion.phase53_third_ne_eighteen
#print axioms UniformCapLeftTailDynamics.PhaseFiftyThreeEighteenExclusion.phase53_third_eq_seventeen_of_high_cases
