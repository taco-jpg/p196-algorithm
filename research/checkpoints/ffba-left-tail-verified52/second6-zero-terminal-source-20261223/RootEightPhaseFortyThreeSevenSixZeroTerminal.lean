import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLeading
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourTrailingRaw
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingPairs
import Lean.PrivateName

/-! The actual second6/reverse0 branch cannot end its same phase49 suffix
with18,8. The proof retains the complete phase48 terminal4 residual and
uses its actual forward inlet1, reverse inlet0 and terminal carry pad.
The accepted generic last-cell, penultimate-cell and remove-last APIs
are reused. No claim that the final source cell is2 is assumed. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenSixRefined PhaseFortyThreeSevenSixReverseZero
open PhaseFortyThreeSevenSevenSameJ PhaseFortyThreeSevenSevenSixtySources
open PhaseFortyThreeSevenSevenSixtyRefined PhaseFortyThreeSevenSixZeroLeading
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeThreeTrailingPairs
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenSixZeroTerminal

macro "ffba_six_zero_terminal_last" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingSources
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeTrailingSources.residual_last_cell))

macro "ffba_six_zero_terminal_penultimate" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeTrailingPairs
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeTrailingPairs.residual_penultimate_cell))

macro "ffba_six_zero_terminal_remove" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyFourTrailingRaw
    `UniformCapLeftTailDynamics.PhaseFiftyFourTrailingRaw.residual_remove_last))

/-- The complete terminal4 cell and preceding target8 bound the next
forward digit. Both permitted last source cells2 and11 are retained. -/
private theorem terminal_eight_preceding_digit_bound
    (a d c e f : Nat) (ha : a≤18) (hd : d≤18) (hc : c≤1)
    (he : e=(d+c)/10) (hf : f=(a+e)/10)
    (hterminal : 2+f+a%10=4)
    (hcell : (a+e)%10+(d+a/10)%10=8) :
    (d+c)%10≤7 := by
  have he1 : e≤1 := by
    clear ha hf hterminal hcell
    omega
  have halast : a=2 ∨ a=11 := by
    clear hd hc he hcell
    by_cases hlow : a<10
    · have ham : a%10=a := Nat.mod_eq_of_lt hlow
      have ha2 : a≤2 := by
        rw [ham] at hterminal
        omega
      have hf0 : f=0 := by omega
      exact Or.inl (by rw [ham] at hterminal; omega)
    · have ham : a%10=a-10 := by omega
      have hf1 : f=1 := by omega
      exact Or.inr (by rw [ham] at hterminal; omega)
  have hecases : e=0 ∨ e=1 := by omega
  have hdrows : d=6 ∨ d=15 := by
    clear ha hf hterminal
    rcases halast with rfl | rfl
    all_goals rcases hecases with rfl | rfl
    all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero] at hcell
    all_goals omega
  clear ha he hf hterminal hcell halast hecases he1
  rcases hdrows with rfl | rfl
  all_goals omega

/-- A bounded source with the actual zero reflected pad cannot produce
the complete suffix18,8,4. Empty and singleton sources are excluded by
the full length equation; the remaining peeled prefix may be empty. -/
theorem phase48_zero_pad_no_eighteen_eight
    (D R : List Nat) (hD : bounded D)
    (hmap : List.zipWith (·+·) (digits D 1++[2+exitCarry D 1])
      (0::(digits D.reverse 0).reverse)=R++[4]) :
    ∀ G : List Nat, R≠G++[18,8] := by
  intro G hR
  have hlength : D.length=R.length := by
    have hh : D.length+1=R.length+1 := by
      simpa only [List.length_zipWith,List.length_append,List.length_cons,
        List.length_nil,digits_length,List.length_reverse,Nat.min_self,
        Nat.reduceAdd] using congrArg List.length hmap
    exact Nat.add_right_cancel hh
  have hDtwo : 2≤D.length := by
    rw [hlength,hR]
    simp only [List.length_append,List.length_cons,List.length_nil,
      Nat.reduceAdd]
    omega
  have hDne : D≠[] := by
    intro hn
    simp only [hn,List.length_nil] at hDtwo
    omega
  obtain ⟨F,a,hDshape⟩ := ffba_three_trailing_pairs_snoc D hDne
  have hFne : F≠[] := by
    intro hn
    simp only [hDshape,hn,List.nil_append,List.length_cons,
      List.length_nil,Nat.reduceAdd] at hDtwo
    omega
  obtain ⟨E,d,hFshape⟩ := ffba_three_trailing_pairs_snoc F hFne
  have hDtwoShape : D=E++[d,a] := by
    simpa only [hFshape,List.append_assoc,List.cons_append,List.nil_append]
      using hDshape
  have hE : bounded E := by
    intro x hx
    apply hD x
    rw [hDtwoShape]
    exact List.mem_append_left _ hx
  have ha : a≤18 := by
    apply hD a
    rw [hDshape]
    exact List.mem_append_right F List.mem_cons_self
  have hd : d≤18 := by
    apply hD d
    rw [hDtwoShape]
    exact List.mem_append_right E List.mem_cons_self
  have hc : exitCarry E 1≤1 := exit_bound E 1 (by decide) hE
  have he : exitCarry F 1=(d+exitCarry E 1)/10 := by
    simp only [hFshape,exit_append,exitCarry]
  have hf : exitCarry D 1=(a+exitCarry F 1)/10 := by
    simp only [hDshape,exit_append,exitCarry]
  have hterminal : 2+exitCarry D 1+a%10=4 := by
    have hh := ffba_six_zero_terminal_last F R a 1 0
      (2+exitCarry D 1) 0 4 (by simpa only [hDshape] using hmap)
    simpa only [Nat.add_zero] using hh
  have hcell : (a+exitCarry F 1)%10+(d+a/10)%10=8 := by
    have hh := ffba_six_zero_terminal_penultimate E (G++[18]) d a 1 0
      (2+exitCarry D 1) 0 8 4
      (by simpa only [hDtwoShape,hR,List.append_assoc,
        List.cons_append,List.nil_append] using hmap)
    simpa only [hFshape,Nat.add_zero] using hh
  have hsmall := terminal_eight_preceding_digit_bound a d
    (exitCarry E 1) (exitCarry F 1) (exitCarry D 1)
    ha hd hc he hf hterminal hcell
  have hcut1 :
      List.zipWith (·+·) (digits F 1++[(a+exitCarry F 1)%10])
        (0::(digits F.reverse (a/10)).reverse)=(G++[18])++[8] := by
    have hh := ffba_six_zero_terminal_remove F R a 1 0
      (2+exitCarry D 1) 0 4 (by simpa only [hDshape] using hmap)
    simpa only [Nat.add_zero,hR,List.append_assoc,List.cons_append,
      List.nil_append] using hh
  have hcut2 := ffba_six_zero_terminal_remove E (G++[18]) d 1 (a/10)
    ((a+exitCarry F 1)%10) 0 8
    (by simpa only [hFshape] using hcut1)
  by_cases hEnil : E=[]
  · have hbad : (d+exitCarry E 1)%10=18 := by
      have hh := congrArg (fun A : List Nat => A.reverse.headD 0) hcut2
      simpa only [hEnil,digits,exitCarry,List.reverse_nil,List.nil_append,
        List.zipWith_cons_cons,List.zipWith_nil_left,List.reverse_append,
        List.reverse_cons,List.cons_append,List.headD_cons,Nat.add_zero]
        using hh
    omega
  · obtain ⟨B,b,hEshape⟩ := ffba_three_trailing_pairs_snoc E hEnil
    have hbad : (d+exitCarry E 1)%10+(b+(d+a/10)/10)%10=18 :=
      ffba_six_zero_terminal_last B G b 1 ((d+a/10)/10)
        ((d+exitCarry E 1)%10) 0 18
        (by simpa only [hEshape] using hcut2)
    have hmod : (b+(d+a/10)/10)%10<10 := Nat.mod_lt _ (by decide)
    omega

/-- This consumes the existing accepted trailing row on the SAME R.
It does not generate a phase50 row from a separately chosen suffix. -/
theorem phase48_eight_sixteen_preceding_fourteen
    (D R G : List Nat) (p a x : Nat) (hD : bounded D)
    (hmap : List.zipWith (·+·) (digits D 1++[2+exitCarry D 1])
      (0::(digits D.reverse 0).reverse)=R++[4])
    (hR : R=G++[p,8])
    (hrows : TrailingPairRows 8 p (exitCarry G 0) a x 16) :
    p=14 ∧ exitCarry G 0=0 ∧ a=8 ∧ x=17 := by
  have hno := phase48_zero_pad_no_eighteen_eight D R hD hmap G
  rcases hrows with h | h | h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  · omega
  · have hp : p=18 := h.2.1
    exact False.elim (hno (by simpa only [hp] using hR))

abbrev SevenSixZeroTerminalTrace (Q : Nat → List Nat) : Prop :=
  ∀ G : List Nat, (Q 49).tail.tail≠G++[18,8]

/-- The same D is identified by the full Q48 word, not by its head.
Both complete parents remain; in particular the phase50/52 terminal16
and10 equations stay in the unchanged leading record. -/
theorem seven_six_zero_terminal_sources
    (Q : Nat → List Nat) (hZero : SevenSixZeroFollowingTrace Q)
    (hLeading : SevenSixZeroLeadingTrace Q) :
    SevenSixZeroFollowingTrace Q ∧ SevenSixZeroLeadingTrace Q ∧
      SevenSixZeroTerminalTrace Q := by
  have hZeroKeep := hZero
  have hLeadingKeep := hLeading
  obtain ⟨w,q,n,r,y,e,h,P0,A0,K0,D0,R0,h45z,h46z,h47z,h48z,h49z,
    hP0,hA0,hK0,hD0,hEvenRest⟩ := hZero.1.1.2.2
  obtain ⟨L,M,P,A,K,D,R,E,U,F,T,h43,h44,h45,h46,h47,h48,h49,
    h50,h51,h52,h53,hMdef,hAdef,hDdef,hEdef,hFdef,hE,hU,hF,hT,
    hEne,hUne,hFne,hTne,hDr,hUr,hFr,hTr,hmap44,hmap46,hmap48,
    hmap50,hmap52,hcut46,hcut48,hcut50,hcut52,hLeadingRows,
    hPrecedingRows,hLset,hFhead,hThead,hTlo,hThi⟩ := hLeading
  have hDsame : D0=D :=
    (List.cons.inj (List.cons.inj (h48z.symm.trans h48)).2).2
  have hD : bounded D := by simpa only [hDsame] using hD0
  have hno := phase48_zero_pad_no_eighteen_eight D R hD hcut48
  refine ⟨hZeroKeep,hLeadingKeep,?_⟩
  intro G
  simpa only [h49,List.tail_cons] using hno G


theorem returning_phase43_seven_six_zero_terminal
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    ((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧ SevenSixZeroFollowingTrace Q) ∧
      SevenSixZeroLeadingTrace Q) ∧
      SevenSixZeroTerminalTrace Q := by
  have hkeep := returning_phase43_seven_six_zero_leading Q h hsix hp hk7 h6
  have hnew := seven_six_zero_terminal_sources Q hkeep.1.2 hkeep.2
  exact ⟨hkeep,hnew.2.2⟩

theorem returning_phase12_two_second9_seven_six_zero_terminal
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    ((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧ SevenSixZeroFollowingTrace Q) ∧
      SevenSixZeroLeadingTrace Q) ∧
      SevenSixZeroTerminalTrace Q := by
  have hkeep := returning_phase12_two_second9_seven_six_zero_leading Q h P hrow12 h9 hk7 h6
  have hnew := seven_six_zero_terminal_sources Q hkeep.1.2 hkeep.2
  exact ⟨hkeep,hnew.2.2⟩

#print axioms phase48_zero_pad_no_eighteen_eight
#print axioms phase48_eight_sixteen_preceding_fourteen
#print axioms seven_six_zero_terminal_sources
#print axioms returning_phase43_seven_six_zero_terminal
#print axioms returning_phase12_two_second9_seven_six_zero_terminal

end PhaseFortyThreeSevenSixZeroTerminal
end UniformCapLeftTailDynamics
