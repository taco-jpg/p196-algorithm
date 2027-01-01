import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenPhaseFortySources
import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyEightNineExclusionRaw
import Lean.PrivateName

/-! The a9 phase40 preimage has actual following reverse1 outlet0.
The same complete terminal10 map is retained before any head is taken.
The earlier physical traces remain literal conjuncts. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseFortyThreeSevenFiveEarlierRows
open PhaseFortyThreeSevenPhaseFortySources PhaseTwelveTwoSecondNineContinuation
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenPhaseFortySourceNine

macro "ffba_phase40_nine_high_head_bound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyEightNineExclusionRaw
    `UniformCapLeftTailDynamics.PhaseFortyEightNineExclusionRaw.phase48_aligned_high_head_bound))

private theorem aligned_zero_one_head_upper
    (P D : List Nat) (hP : bounded P)
    (hPr : exitCarry P.reverse 1=1)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned P 0 1) :
    D.headD 0≤17 := by
  cases P with
  | nil =>
    simpa only [hDword,N152CarrySeparation.NeutralRunInverse.aligned,
      List.reverse_nil,digits,List.zipWith_nil_left,List.headD_nil]
      using (by decide : (0:Nat)≤17)
  | cons p T =>
    have hp : p≤18 := hP p List.mem_cons_self
    have hT : bounded T := by
      intro x hx
      exact hP x (List.mem_cons_of_mem p hx)
    let u := exitCarry T.reverse 1
    have hu : u≤1 := exit_bound T.reverse 1 (by decide)
      (fun x hx => hT x (List.mem_reverse.mp hx))
    have hcarry : (p+u)/10=1 := by
      simpa only [u,List.reverse_cons,exit_append,exitCarry] using hPr
    have hbound := ffba_phase40_nine_high_head_bound p u hp hu hcarry
    simpa only [hDword,aligned_cons,List.headD_cons,Nat.add_zero,u] using hbound

abbrev Phase40NineCompleteSources (P D R : List Nat) : Prop :=
  bounded P ∧ bounded D ∧ bounded R ∧
    exitCarry P.reverse 1=1 ∧
    D=N152CarrySeparation.NeutralRunInverse.aligned P 0 1 ∧
    exitCarry D.reverse 1=1 ∧
    phase40FourteenTail 9 D=R++[10] ∧
    D≠[] ∧ R≠[] ∧ D.length=R.length ∧
    9≤D.headD 0 ∧ D.headD 0≤17 ∧ R.headD 0≤8

/-- The full terminal10 equation rules out the empty source and target
before extracting their heads. Their following suffixes may be empty. -/
theorem phase40_nine_complete_following_zero
    (P D R : List Nat) (hP : bounded P) (hD : bounded D) (hR : bounded R)
    (hPr : exitCarry P.reverse 1=1)
    (hDword : D=N152CarrySeparation.NeutralRunInverse.aligned P 0 1)
    (hDr : exitCarry D.reverse 1=1)
    (hmap : phase40FourteenTail 9 D=R++[10]) :
    exitCarry R.reverse 1=0 ∧ Phase40NineCompleteSources P D R := by
  have hlen : D.length=R.length := by
    have hh := congrArg List.length hmap
    simp [phase40FourteenTail,digits_length] at hh
    omega
  have hDne : D≠[] := by
    intro hd
    have hr : R=[] := by
      apply List.length_eq_zero_iff.mp
      simpa only [hd,List.length_nil] using hlen.symm
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    have hbad : (5:Nat)=10 := by
      simpa only [hd,hr,phase40FourteenTail,List.reverse_nil,digits,exitCarry,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hh
    omega
  have hRne : R≠[] := by
    intro hr
    apply hDne
    apply List.length_eq_zero_iff.mp
    simpa only [hr,List.length_nil] using hlen
  have hDupper := aligned_zero_one_head_upper P D hP hPr hDword
  obtain ⟨d,U,hDcons⟩ := List.exists_cons_of_ne_nil hDne
  obtain ⟨r,V,hRcons⟩ := List.exists_cons_of_ne_nil hRne
  have hU : bounded U := by
    intro x hx
    apply hD x
    rw [hDcons]
    exact List.mem_cons_of_mem d hx
  have hV : bounded V := by
    intro x hx
    apply hR x
    rw [hRcons]
    exact List.mem_cons_of_mem r hx
  have hu : exitCarry U.reverse 1≤1 := exit_bound U.reverse 1 (by decide)
    (fun x hx => hU x (List.mem_reverse.mp hx))
  have hv : exitCarry V.reverse 1≤1 := exit_bound V.reverse 1 (by decide)
    (fun x hx => hV x (List.mem_reverse.mp hx))
  have hdout : (d+exitCarry U.reverse 1)/10=1 := by
    simpa only [hDcons,List.reverse_cons,exit_append,exitCarry] using hDr
  have hdlo : 9≤d := by omega
  have hdhi : d≤17 := by simpa only [hDcons,List.headD_cons] using hDupper
  have hzero :
      List.zipWith (·+·) (digits D 1++[4+exitCarry D 1])
        (0::(digits D.reverse 1).reverse)=R++[10] := by
    simpa only [phase40FourteenTail,hDr,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod] using hmap
  have hrhead : (d+1)%10=r := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hzero
    simpa only [hDcons,hRcons,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.add_zero] using hh
  have hrhi : r≤8 := by omega
  have hout : (r+exitCarry V.reverse 1)/10=0 := by omega
  have hRzero : exitCarry R.reverse 1=0 := by
    simpa only [hRcons,List.reverse_cons,exit_append,exitCarry] using hout
  have hDlower : 9≤D.headD 0 := by simpa only [hDcons,List.headD_cons] using hdlo
  have hRupper : R.headD 0≤8 := by simpa only [hRcons,List.headD_cons] using hrhi
  exact ⟨hRzero,hP,hD,hR,hPr,hDword,hDr,hmap,hDne,hRne,hlen,
    hDlower,hDupper,hRupper⟩

/-- Select the a9 arm of the existing complete preimage record. The same
P, D and R are retained, including the true quotient a/10=0. -/
theorem phase40_five_nine_following_zero
    (A B R : List Nat) (hPre : Phase40FivePreimage A B R)
    (hR : bounded R) (hA9 : A.headD 0=9) :
    Phase40FivePreimage A B R ∧ exitCarry R.reverse 1=0 ∧
      ∃ P D, A=9::P ∧ B=9::D ∧ Phase40NineCompleteSources P D R := by
  have hkeep := hPre
  obtain ⟨a,P,b,D,r,hAword,hP,hBword,hD,hDdef,hrdef,hrle,
    hAout,hbdef,hres,hrem,hRows⟩ := hPre
  have ha : a=9 := by simpa only [hAword,List.headD_cons] using hA9
  have hselected : b=9 ∧ exitCarry P.reverse 1=1 ∧ r=1 := by
    rcases hRows with h10 | h9 | h14
    · have hten := h10.1
      omega
    · exact ⟨h9.2.2.1,h9.2.1,h9.2.2.2⟩
    · have hfourteen := h14.1
      omega
  have hD01 : D=N152CarrySeparation.NeutralRunInverse.aligned P 0 1 := by
    simpa only [ha,Nat.reduceDiv] using hDdef
  have hDr : exitCarry D.reverse 1=1 := hrdef.symm.trans hselected.2.2
  have hmap9 : phase40FourteenTail 9 D=R++[10] := by
    simpa only [hselected.1] using hrem
  have hraw := phase40_nine_complete_following_zero P D R hP hD hR
    hselected.2.1 hD01 hDr hmap9
  have hAword9 : A=9::P := by simpa only [ha] using hAword
  have hBword9 : B=9::D := by simpa only [hselected.1] using hBword
  exact ⟨hkeep,hraw.1,P,D,hAword9,hBword9,hraw.2⟩

abbrev SevenPhase40NineFollowingTrace (Q : Nat → List Nat) : Prop :=
  (Q 39).tail.tail.headD 0=9 →
    (Q 41).tail.tail.headD 0=5 →
    exitCarry (Q 41).tail.tail.tail.reverse 1=0

private theorem phase40_actual_nine_following_zero
    (Q : Nat → List Nat) (hTrace : SevenPhase40Trace Q) :
    SevenPhase40NineFollowingTrace Q := by
  intro hA9 hC5
  obtain ⟨A,B,C,hQ39,hAliteral,hA,hAne,hAr,hQ40,hBdef,hB,hBne,
    hQ41,hCliteral,hC,hCne,hCf,hCr,hmap,hres,hlen,hlow,hhigh,hPre⟩ := hTrace
  have hA9' : A.headD 0=9 := by simpa only [hAliteral] using hA9
  have hC5' : C.headD 0=5 := by simpa only [hCliteral] using hC5
  have hCword := ffba_five_six_word_of_head C 5 hC5' (by decide)
  have hR : bounded C.tail := by
    intro x hx
    apply hC x
    rw [hCword]
    exact List.mem_cons_of_mem 5 hx
  have hnew := phase40_five_nine_following_zero A B C.tail (hPre hC5') hR hA9'
  simpa only [hCliteral] using hnew.2.1

/-- The complete general phase40 producer is preserved literally. -/
theorem returning_phase43_seven_phase40_nine_following_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    ((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q) ∧ SevenPhase40Trace Q) ∧
      SevenPhase40NineFollowingTrace Q := by
  have hkeep := returning_phase43_seven_phase40_sources Q h hsix hp hk7
  exact ⟨hkeep,phase40_actual_nine_following_zero Q hkeep.2⟩

/-- The selected head5 producer and all of its complete words remain the
first conjunct; the new outlet is on its literal Q41 triple tail. -/
theorem returning_phase43_seven_five_phase40_nine_following_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) (h5 : (Q 49).headD 0=5) :
    (SevenFiveEarlierCompleteTrace Q ∧ SevenPhase40Trace Q) ∧
      SevenPhase40NineFollowingTrace Q := by
  have hkeep := returning_phase43_seven_five_phase40_sources Q h hsix hp hk7 h5
  exact ⟨hkeep,phase40_actual_nine_following_zero Q hkeep.2⟩

/-- Preserve the original terminal2 and phase33-second9 premises and the
entire earlier producer before adding the conditional actual outlet. -/
theorem returning_phase12_two_second9_seven_five_phase40_nine_following_zero
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7) (h5 : (Q 49).headD 0=5) :
    ((SecondNineContinuationTrace Q ∧ SevenFiveEarlierCompleteTrace Q) ∧
      SevenPhase40Trace Q) ∧ SevenPhase40NineFollowingTrace Q := by
  have hkeep := returning_phase12_two_second9_seven_five_phase40_sources
    Q h P hrow12 h9 hk7 h5
  exact ⟨hkeep,phase40_actual_nine_following_zero Q hkeep.2⟩

#print axioms phase40_nine_complete_following_zero
#print axioms phase40_five_nine_following_zero
#print axioms returning_phase43_seven_phase40_nine_following_zero
#print axioms returning_phase43_seven_five_phase40_nine_following_zero
#print axioms returning_phase12_two_second9_seven_five_phase40_nine_following_zero
end PhaseFortyThreeSevenPhaseFortySourceNine
end UniformCapLeftTailDynamics
