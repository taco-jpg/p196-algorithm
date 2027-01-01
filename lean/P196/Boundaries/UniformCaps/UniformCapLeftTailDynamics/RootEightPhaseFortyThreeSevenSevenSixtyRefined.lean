import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenSixtySources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeFiveFollowing

/-! The existing raw phase52 following-port theorem applies to the same
generic Y/S witnesses. It supplies the missing implication without a K3
physical premise, excludes the explicit extra row, and retains the
complete earlier K7 continuation before attaching the four-row trace. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeThreeSameJ PhaseFortyThreeThreeFiveFollowing
open PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenLaterSources
open PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenSevenEarlier PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyThreeSevenSevenSixtyRefined

/-- This is only a projection of the existing nine correlated rows.
The phase52 classification and its proof are reused unchanged. -/
private theorem five_target_selects_nine
    (j c y e : Nat) (hRows : FifteenNineSourceRows j c y 5 e) :
    y=9 := by
  rcases hRows with h9 | h10zero | h10one | h11zero | h11one |
    h14 | h15zero | h15one | h16
  · exact h9.2.2.1
  · exact False.elim ((by decide : (5:Nat)≠6) h10zero.2.2.2)
  · exact False.elim ((by decide : (5:Nat)≠7) h10one.2.2.2)
  · exact False.elim ((by decide : (5:Nat)≠8) h11zero.2.2.2)
  · exact False.elim ((by decide : (5:Nat)≠9) h11one.2.2.2)
  · exact h14.2.2.1
  · exact False.elim ((by decide : (5:Nat)≠7) h15zero.2.2.2)
  · exact False.elim ((by decide : (5:Nat)≠8) h15one.2.2.2)
  · exact False.elim ((by decide : (5:Nat)≠9) h16.2.2.2)

/-- The complete terminal10 equation concerns the actual Y and S.
The raw supplier allows empty following tails; no additional width,
carry, physical K3 premise, or new shifted-prefix bridge is used. -/
theorem same_j_five_following
    (Q : Nat → List Nat) (hSame : ThreeSameJTrace Q) :
    (Q 53).tail.headD 0=5 →
      exitCarry (Q 53).tail.tail.reverse 1=1 := by
  intro h5
  obtain ⟨z,R,X,J,Y,S,h49,h50,h51,h52,h53,hR,hRne,hX,hJ,hJne,
    hY,hYne,hS,hSne,hJf,hJr,hSr,hzr,hXword,hYword,hmap50,hmap52,
    hrows52,hrows50,hS9⟩ := hSame
  have hS5 : S.headD 0=5 := by
    simpa only [h53,List.tail_cons] using h5
  have hselected :
      FifteenNineSourceRows (J.headD 0) (exitCarry J.tail.reverse 1)
        (Y.headD 0) 5 (exitCarry Y.tail.reverse 1) := by
    simpa only [hS5] using hrows52
  have hY9 : Y.headD 0=9 :=
    five_target_selects_nine (J.headD 0) (exitCarry J.tail.reverse 1)
      (Y.headD 0) (exitCarry Y.tail.reverse 1) hselected
  obtain ⟨y,D,hYshape⟩ := List.exists_cons_of_ne_nil hYne
  have hy : y=9 := by
    simpa only [hYshape,List.headD_cons] using hY9
  have hYword9 : Y=9::D := by
    simpa only [hy] using hYshape
  obtain ⟨s,T,hSshape⟩ := List.exists_cons_of_ne_nil hSne
  have hs : s=5 := by
    simpa only [hSshape,List.headD_cons] using hS5
  have hSword5 : S=5::T := by
    simpa only [hs] using hSshape
  have hD : bounded D := by
    intro x hx
    apply hY x
    rw [hYword9]
    exact List.mem_cons_of_mem 9 hx
  have hT : bounded T := by
    intro x hx
    apply hS x
    rw [hSword5]
    exact List.mem_cons_of_mem 5 hx
  have hmap :
      phase52FifteenResidual (9::D)=(5::T)++[10] := by
    simpa only [hYword9,hSword5] using hmap52
  have hraw := phase52_nine_five_following D T hD hT hmap
  simpa only [h53,hSword5,List.tail_cons] using hraw.2.2

/-- The explicit extra row is incompatible with the actual same-J map.
Its original phase54 and phase56 words are not replaced by fresh tails. -/
theorem seven_seven_five_zero_impossible
    (Q : Nat → List Nat) (hSame : SevenSevenSameJTrace Q)
    (hExtra : FiftyThreeFiveZeroTrace Q) : False := by
  have hgeneric := seven_seven_generic_same_j Q hSame
  have hFollowing := same_j_five_following Q hgeneric.1
  obtain ⟨T,V,B,h53,h54,h55,h56,hT,hTne,hV,hVne,hB,hBne,
    hTf,hTr,hVword,hVT,hBf,hBr,hfull54,hmap54,hBlen⟩ := hExtra
  have h5 : (Q 53).tail.headD 0=5 := by
    simp only [h53,List.tail_cons,List.headD_cons]
  have h0 : exitCarry (Q 53).tail.tail.reverse 1=0 := by
    simpa only [h53,List.tail_cons] using hTr
  exact Nat.zero_ne_one (h0.symm.trans (hFollowing h5))

abbrev SevenSevenSixtyRefined (Q : Nat → List Nat) : Prop :=
  ((Q 53).tail.headD 0=5 →
    exitCarry (Q 53).tail.tail.reverse 1=1) ∧
  (¬ FiftyThreeFiveZeroTrace Q) ∧ ThreeSixtySourceTrace Q

/-- The same generic following implication discharges the original
four-row supplier's exact premise. No scalar classification is repeated. -/
theorem seven_seven_sixty_refined
    (Q : Nat → List Nat) (hSame : SevenSevenSameJTrace Q)
    (h54 : FiftyFourFiftyFiveTrace Q)
    (hHeads : FiftySixSixtyHeadRows Q) :
    SevenSevenSameJTrace Q ∧ FiftyFourFiftyFiveTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyRefined Q := by
  have hgeneric := seven_seven_generic_same_j Q hSame
  have hFollowing := same_j_five_following Q hgeneric.1
  have hNoExtra : ¬ FiftyThreeFiveZeroTrace Q := by
    intro hExtra
    exact seven_seven_five_zero_impossible Q hSame hExtra
  have hSixty := three_same_j_sixty_sources Q hgeneric.1 hFollowing h54 hHeads
  exact ⟨hSame,h54,hHeads,hFollowing,hNoExtra,hSixty⟩

theorem returning_phase43_seven_seven_sixty_refined
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    (((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧ SevenSevenSixtyRefined Q := by
  have hkeep := returning_phase43_seven_seven_sixty_sources Q h hsix hp hk7
  have hnew := seven_seven_sixty_refined Q hkeep.1.2 hkeep.2.1 hkeep.2.2.2.1
  exact ⟨hkeep,hnew.2.2.2⟩

theorem returning_phase12_two_second9_seven_seven_sixty_refined
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) :
    (((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧ SevenSevenSixtyRefined Q := by
  have hkeep := returning_phase12_two_second9_seven_seven_sixty_sources Q h P hrow12 h9 hk7
  have hnew := seven_seven_sixty_refined Q hkeep.1.2 hkeep.2.1 hkeep.2.2.2.1
  exact ⟨hkeep,hnew.2.2.2⟩

#print axioms same_j_five_following
#print axioms seven_seven_five_zero_impossible
#print axioms seven_seven_sixty_refined
#print axioms returning_phase43_seven_seven_sixty_refined
#print axioms returning_phase12_two_second9_seven_seven_sixty_refined
end PhaseFortyThreeSevenSevenSixtyRefined
end UniformCapLeftTailDynamics
