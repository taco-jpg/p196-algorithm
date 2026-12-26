import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenNoEight
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenSixtyRefined
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeFiveZeroNoTwo
import Lean.PrivateName

/-! The actual K7 phase49 second entry four is incompatible with the
complete phase48 terminal4 equation. The same R is identified from the
earlier Q49 word and the existing late phase50 row. The established
K5 raw terminal4 reversal theorem is reused without a physical K5
premise or a new shifted-nine proof. Second entries six and eight
remain open. Every complete earlier producer is retained. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenPhaseFortyTwoLower
open PhaseFortyThreeSevenPhaseFortySources
open PhaseFortyThreeSevenSevenEarlier PhaseFortyThreeSevenSevenOpeningRows
open PhaseFortyThreeSevenSevenPreimages PhaseFortyThreeSevenSevenNoEight
open PhaseFortyThreeSevenSevenSameJ PhaseFortyThreeSevenSevenSixtySources
open PhaseFortyThreeSevenSevenSixtyRefined PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeFiveZeroSuffixRows PhaseFortyThreeFiveZeroNoTwo
open PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortyThreeSevenSevenFourExclusion

macro "ffba_seven_four_source_head" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenNoEight
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSevenNoEight.four_source_head))

/-- This projects the existing five late rows at their actual first
coordinate. The row classification itself is reused unchanged. -/
private theorem phase50_four_row_reverse_zero
    (z r x j c : Nat) (hRows : ThreeSixtyPhase50Rows z r x j c)
    (hz4 : z=4) : r=0 := by
  rcases hRows with h4 | h60 | h61 | h8 | h9
  · exact h4.2.1
  · exact False.elim ((by decide : (4:Nat)≠6) (hz4.symm.trans h60.1))
  · exact False.elim ((by decide : (4:Nat)≠6) (hz4.symm.trans h61.1))
  · exact False.elim ((by decide : (4:Nat)≠8) (hz4.symm.trans h8.1))
  · exact False.elim ((by decide : (4:Nat)≠9) (hz4.symm.trans h9.1))

/-- Factor the entire actual phase48 map, including its terminal4.
The empty source is excluded by its literal head7. The following D
and R may be empty. The existing raw supplier returns the exact
reversed terminal word and its inlet-one to inlet-zero transport. -/
theorem phase48_four_tail_reverse_one
    (Y R : List Nat) (hY : bounded Y) (hR : bounded R)
    (hmap : sevenPhase48Residual Y 14=(4::R)++[4]) :
    sevenPhase48Residual Y 14=(4::R)++[4] ∧
      ∃ D : List Nat, Y=9::D ∧ bounded D ∧
        exitCarry D.reverse 0=0 ∧
        phase48TwelveAfterSecond 9 D=R++[4] ∧
        ShiftedNinePrefix.word D.reverse (2+exitCarry D 1)=4::R.reverse ∧
        exitCarry R.reverse 0=1 := by
  cases Y with
  | nil =>
    have hh := congrArg (fun A : List Nat => A.headD 0) hmap
    simp only [sevenPhase48Residual,digits,exitCarry,List.reverse_nil,
      List.nil_append,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.reduceAdd,Nat.reduceMod] at hh
    omega
  | cons y D =>
    have hy : y≤18 := hY y List.mem_cons_self
    have hr : exitCarry (y::D).reverse 0≤1 :=
      exit_bound (y::D).reverse 0 (by decide)
        (fun x hx => hY x (List.mem_reverse.mp hx))
    have hmod : (14+exitCarry (y::D).reverse 0)%10=
        4+exitCarry (y::D).reverse 0 := by omega
    have hh := congrArg (fun A : List Nat => A.headD 0) hmap
    have hcell : (y+1)%10+4+exitCarry (y::D).reverse 0=4 := by
      simpa only [sevenPhase48Residual,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,hmod,Nat.add_assoc] using hh
    obtain ⟨hy9,hrev⟩ :=
      ffba_seven_four_source_head y (exitCarry (y::D).reverse 0) hy hcell
    rcases hy9 with rfl
    have hD : bounded D := by
      intro x hx
      exact hY x (List.mem_cons_of_mem 9 hx)
    have hquot : (9+exitCarry D.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hrev
    have hD0 : exitCarry D.reverse 0=0 := by omega
    have hreflect : (digits (9::D).reverse 0).reverse=
        9::(digits D.reverse 0).reverse := by
      rw [List.reverse_cons,digits_append,hD0]
      simp only [digits,Nat.reduceAdd,Nat.reduceMod,
        List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append]
    have hfactor :
        sevenPhase48Residual (9::D) 14=4::phase48TwelveAfterSecond 9 D := by
      simp only [sevenPhase48Residual,phase48TwelveAfterSecond,
        hreflect,hrev,hD0,digits,exitCarry,List.cons_append,
        List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero,Nat.zero_add]
    have hwhole : 4::phase48TwelveAfterSecond 9 D=4::(R++[4]) := by
      simpa only [List.cons_append] using hfactor.symm.trans hmap
    have htail : phase48TwelveAfterSecond 9 D=R++[4] :=
      (List.cons.inj hwhole).2
    have hraw := phase48_nine_terminal_four_reverse_one D R hD hR hD0 htail
    exact ⟨hmap,D,rfl,hD,hD0,htail,hraw.1,hraw.2⟩

/-- Both full producer records refer to the same Q49. Their literal
words identify H=4::R before the phase48 and phase50 outlets are joined.
No independent carry or replacement suffix enters the contradiction. -/
theorem seven_seven_second_four_impossible
    (Q : Nat → List Nat) (hEarlier : SevenSevenEarlierTrace Q)
    (hSixty : ThreeSixtySourceTrace Q)
    (h4 : (Q 49).tail.headD 0=4) : False := by
  obtain ⟨L,M,W,N,Z,Y48,H49,_h43,_h44word,_h45,_h46word,_h47,
    _h48word,h49,_hL,_hM,_hW,_hN,_hZ,hY48,_hH49,
    _hLne,_hMne,_hWne,_hNne,_hZtwo,_hYtwo,_hHtwo,
    _hLf,_hLr,_hWf,_hWr,_hZf,_hZr,_hHf,_hHr,
    _hMdef,_hNdef,_hYdef,_h44,_h46,h48,
    _hML,_hWL,_hNW,_hZW,_hYZ,_hHZ,_hL9,_hL15,_hH4⟩ := hEarlier
  obtain ⟨z,s,t,q,a,d,R,X,J,Y52,S,T,V,B,
    h49late,_h50,_h51,_h52,_h53,_hSword,_h54,_h55,_h56,
    hR,_hX,_hJ,_hY52,_hS,_hT,_hTne,_hV,_hB,_hBne,_ht,_hq,
    _hSr,_hTf,_hBf,_hVword,_ha,_hd,_hMap54,_hBlen,
    _hMap50,_hMap52,_hRows60,_hRows52,hRows50⟩ := hSixty
  have hz4 : z=4 := by
    simpa only [h49late,List.tail_cons,List.headD_cons] using h4
  have hHsame : H49=4::R := by
    have hh : H49=z::R := (List.cons.inj (h49.symm.trans h49late)).2
    simpa only [hz4] using hh
  have hmap : sevenPhase48Residual Y48 14=(4::R)++[4] := by
    simpa only [hHsame] using h48
  have hzero := phase50_four_row_reverse_zero z (exitCarry R.reverse 0)
    (X.headD 0) (J.headD 0) (exitCarry J.tail.reverse 1) hRows50 hz4
  obtain ⟨_hMap,D,_hYword,_hD,_hD0,_hTail,_hReverse,hone⟩ :=
    phase48_four_tail_reverse_one Y48 R hY48 hR hmap
  exact Nat.zero_ne_one (hzero.symm.trans hone)

/-- Preserve both complete physical producers, including the earlier
preimages and all phase44/46/48/50/52 terminal equations. -/
theorem returning_phase43_seven_second_ne_four
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    ((((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
    ((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧ SevenSevenSixtyRefined Q) ∧
    (Q 49).tail.headD 0≠4 := by
  have hNoEight := returning_phase43_seven_seven_no_eight Q h hsix hp hk7
  have hLate := returning_phase43_seven_seven_sixty_refined Q h hsix hp hk7
  refine ⟨hNoEight,hLate,?_⟩
  intro h4
  exact seven_seven_second_four_impossible Q hLate.1.1.1.2 hLate.2.2.2 h4

/-- Retain the original phase12 terminal2 and phase33 second9 cut, both
complete producers, and the identical phase49 tail exclusion. -/
theorem returning_phase12_two_second9_seven_second_ne_four
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) :
    ((((((SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
    ((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧ SevenSevenSixtyRefined Q) ∧
    (Q 49).tail.headD 0≠4 := by
  have hNoEight := returning_phase12_two_second9_seven_seven_no_eight
    Q h P hrow12 h9 hk7
  have hLate := returning_phase12_two_second9_seven_seven_sixty_refined
    Q h P hrow12 h9 hk7
  refine ⟨hNoEight,hLate,?_⟩
  intro h4
  exact seven_seven_second_four_impossible Q hLate.1.1.1.2 hLate.2.2.2 h4

#print axioms phase48_four_tail_reverse_one
#print axioms seven_seven_second_four_impossible
#print axioms returning_phase43_seven_second_ne_four
#print axioms returning_phase12_two_second9_seven_second_ne_four

end PhaseFortyThreeSevenSevenFourExclusion
end UniformCapLeftTailDynamics
