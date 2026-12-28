import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenNoEight
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
import Lean.PrivateName

/-! Earlier necessary rows for the same t16, phase45 fourth13 branch.
The accepted phase38 map bounds the actual phase39 third coefficient.
The complete phase40, phase42 and phase44 producers remain unchanged.
This source is uncompiled and does not assert a whole-branch exclusion. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting PhaseEightSixteenPrefix
open PhaseThirtyNinePrefixFilters
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenSevenPreimages
open PhaseFortyThreeSevenSevenNoEight PhaseFortyThreeSevenPhaseFortySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneNineSeventeen
open PhaseFortyThreeSevenEightElevenOneSixteenRemaining
open PhaseFortyThreeSevenSixRefined PhaseFortyNineSevenNineExclusion
open PhaseFortyThreeTwoSameJ
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "t16_phase38_start_state" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.start_state))

macro "t16_phase38_normal_step" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.scan_normal_step))

macro "t16_phase38_head_upper" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNinePrefixFilters
    `UniformCapLeftTailDynamics.PhaseThirtyNinePrefixFilters.scan_head_upper))

macro "t16_phase40_cons_factor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenPhaseFortySources
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenPhaseFortySources.phase40_fourteen_cons_factor))

namespace PhaseFortyThreeSevenEightSixteenEarlierPreimages

/-- Two existing scan steps leave base3. The complete final border is
retained even when the remaining source is empty. -/
theorem phase38_eleven_six_third_upper
    (R Z : List Nat) (z : Nat) (hR : bounded R)
    (hmap : phase8Prefix R 8=11::6::z::Z) :
    phase8Prefix R 8=11::6::z::Z ∧ z≤13 := by
  have hstart : (7+exitCarry R.reverse 0)+1=8+exitCarry R.reverse 0 :=
    t16_phase38_start_state (exitCarry R.reverse 0)
  have hmap0 : phase38Scan R 1 (7+exitCarry R.reverse 0)=11::6::z::Z := hmap
  obtain ⟨a0,A0,hR0,hA0,hi1,hcut1,hstate1⟩ :=
    t16_phase38_normal_step R (6::z::Z) 1 (7+exitCarry R.reverse 0) 8 11
      hR (by decide) (by intro hz; cases hz) hstart
      (by decide) (by decide) hmap0
  let i1 := (a0+1)/10
  let p1 := (a0+exitCarry A0.reverse 0)%10
  have hs1 : p1+i1=3+exitCarry A0.reverse 0 := hstate1
  obtain ⟨a1,A1,hR1,hA1,hi2,hcut2,hstate2⟩ :=
    t16_phase38_normal_step A0 (z::Z) i1 p1 3 6 hA0 hi1
      (by intro hz; cases hz) hs1 (by decide) (by decide) hcut1.symm
  have hs2 : (a1+exitCarry A1.reverse 0)%10+(a1+i1)/10=
      3+exitCarry A1.reverse 0 := hstate2
  have hu := t16_phase38_head_upper A1 ((a1+i1)/10)
    ((a1+exitCarry A1.reverse 0)%10) 3 hA1 hs2
  exact ⟨hmap,by simpa only [←hcut2,List.headD_cons] using hu⟩

/-- The complete accepted earlier trace is retained. Its phase38 source
is identified by the actual Q39 equality, not by a selected inverse word. -/
theorem phase39_eleven_six_head_upper
    (Q : Nat → List Nat) (A : List Nat)
    (h37 : PhaseThirtySevenFortyTerminalTrace Q)
    (hQ39 : Q 39=11::6::A) :
    PhaseThirtySevenFortyTerminalTrace Q ∧ A.headD 0≤13 := by
  refine ⟨h37,?_⟩
  cases A with
  | nil => exact (by decide : (0:Nat)≤13)
  | cons a P =>
    obtain ⟨T,R,L,h37word,hT,hTne,hTf,hTr,hRword,hR,h38,hLword,hL,h39,hrest⟩ := h37
    have hmap : phase8Prefix R 8=11::6::a::P :=
      hLword.symm.trans (h39.symm.trans hQ39)
    exact (phase38_eleven_six_third_upper R P a hR hmap).2

private theorem opening_five_heads (l t m u : Nat)
    (hrows : SevenSevenOpeningRows l t m u 5) : l=9 ∨ l=14 := by
  rcases hrows with h | h | h | h | h | h <;> omega

def SixteenEarlyFortyTwoRows (l c t n r : Nat) : Prop :=
  (l=9 ∧ c=6 ∧ t=0 ∧ n=12 ∧ r=1) ∨
  (l=14 ∧ c=8 ∧ t=1 ∧ n=17 ∧ r=1)

private theorem no_eight_five_rows (l c t n r : Nat)
    (hl : l=9 ∨ l=14) (hrows : SevenSevenPhase42RefinedRows l c t n r) :
    SixteenEarlyFortyTwoRows l c t n r := by
  rcases hrows with h | h | h | h | h
  · exact Or.inl h
  · rcases hl with hl | hl <;> omega
  · rcases hl with hl | hl <;> omega
  · exact Or.inr h
  · rcases hl with hl | hl <;> omega

def Phase40SixEightRows (a b c : Nat) : Prop :=
  (a=10 ∧ b=1 ∧ c=6) ∨ (a=11 ∧ b=3 ∧ c=8)

private theorem phase40_six_eight_scalar
    (a d b r c : Nat) (ha : a≤13) (hd : d≤1) (hr : r≤1)
    (hquot : (a+d)/10=1) (hb : b=a%10+(a+d)%10)
    (hcell : (b+1)%10+4+(b+r)/10=c) (hc : c=6 ∨ c=8) :
    d=1 ∧ Phase40SixEightRows a b c := by
  have ha9 : 9≤a := by omega
  by_cases h9 : a=9
  · have hd1 : d=1 := by omega
    have hb9 : b=9 := by
      simpa only [h9,hd1,Nat.reduceAdd,Nat.reduceMod] using hb
    rcases hc with hc | hc <;> omega
  · have ha10 : 10≤a := by omega
    have ham : a%10=a-10 := by omega
    have hadm : (a+d)%10=a+d-10 := by omega
    have hbsmall : b≤7 := by omega
    have hbm : (b+1)%10=b+1 := by omega
    have hbr : (b+r)/10=0 := by omega
    have hlinear : c=b+5 := by omega
    rcases hc with hc | hc
    · exact ⟨by omega,Or.inl ⟨by omega,by omega,hc⟩⟩
    · exact ⟨by omega,Or.inr ⟨by omega,by omega,hc⟩⟩

private theorem phase40_six_eight_inlet (a b c : Nat)
    (hrows : Phase40SixEightRows a b c) : a/10=1 := by
  rcases hrows with h | h
  · simp only [h.1,Nat.reduceDiv]
  · simp only [h.1,Nat.reduceDiv]

abbrev Phase40SixEightSources (A B C : List Nat) : Prop :=
  ∃ (a b c : Nat) (P D R : List Nat),
    A=a::P ∧ B=b::D ∧ C=c::R ∧
    bounded P ∧ bounded D ∧ bounded R ∧
    D=aligned P 1 1 ∧ exitCarry P.reverse 1=1 ∧
    phase40AfterFourteen B=C++[10] ∧
    phase40FourteenTail b D=R++[10] ∧ Phase40SixEightRows a b c

/-- The new phase38 upper bound selects the actual low1 preimages of
the phase40 heads6/8. Both complete terminal10 equations remain. -/
theorem phase40_six_eight_complete_sources
    (A B C : List Nat) (hA : bounded A) (hB : bounded B) (hC : bounded C)
    (hAne : A≠[]) (hCne : C≠[])
    (hAr : exitCarry A.reverse 1=1) (hAupper : A.headD 0≤13)
    (hBword : B=aligned A 0 1)
    (hmap : phase40AfterFourteen B=C++[10])
    (hCheads : C.headD 0=6 ∨ C.headD 0=8) :
    phase40AfterFourteen B=C++[10] ∧ Phase40SixEightSources A B C := by
  refine ⟨hmap,?_⟩
  obtain ⟨a,P,hAshape⟩ := List.exists_cons_of_ne_nil hAne
  obtain ⟨c,R,hCshape⟩ := List.exists_cons_of_ne_nil hCne
  have hP : bounded P := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem a hx
  have hR : bounded R := by
    intro x hx
    apply hC x
    rw [hCshape]
    exact List.mem_cons_of_mem c hx
  have ha : a≤13 := by simpa only [hAshape,List.headD_cons] using hAupper
  let d := exitCarry P.reverse 1
  have hd : d≤1 := exit_bound P.reverse 1 (by decide)
    (fun x hx => hP x (List.mem_reverse.mp hx))
  have hquot : (a+d)/10=1 := by
    simpa only [hAshape,d,List.reverse_cons,exit_append,exitCarry] using hAr
  let b := a%10+(a+d)%10
  let D := aligned P (a/10) 1
  have hBshape : B=b::D := by
    have hh := hBword.trans (congrArg (fun X : List Nat => aligned X 0 1) hAshape)
    exact hh.trans (by simpa only [b,D,d,Nat.add_zero] using aligned_cons a P 0 1)
  have hD : bounded D := by
    intro x hx
    apply hB x
    rw [hBshape]
    exact List.mem_cons_of_mem b hx
  let r := exitCarry D.reverse 1
  have hr : r≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hcell : (b+1)%10+4+(b+r)/10=c := by
    have hh := congrArg (fun X : List Nat => X.headD 0) hmap
    simpa only [hBshape,hCshape,phase40AfterFourteen,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,exit_append,
      exitCarry,r,Nat.add_assoc] using hh
  have hc : c=6 ∨ c=8 := by
    simpa only [hCshape,List.headD_cons] using hCheads
  have hrows := phase40_six_eight_scalar a d b r c ha hd hr hquot rfl hcell hc
  have hi : a/10=1 := phase40_six_eight_inlet a b c hrows.2
  have hDword : D=aligned P 1 1 := by
    exact congrArg (fun i : Nat => N152CarrySeparation.NeutralRunInverse.aligned P i 1) hi
  have htail : phase40FourteenTail b D=R++[10] := by
    have hh := hmap
    rw [hBshape,hCshape,t16_phase40_cons_factor] at hh
    simpa only [List.cons_append,List.tail_cons] using congrArg List.tail hh
  exact ⟨a,b,c,P,D,R,hAshape,hBshape,hCshape,hP,hD,hR,
    hDword,hrows.1,hmap,htail,hrows.2⟩

private theorem phase40_source_rows (A B C : List Nat)
    (hpre : Phase40SixEightSources A B C) :
    Phase40SixEightRows (A.headD 0) (B.headD 0) (C.headD 0) := by
  obtain ⟨a,b,c,P,D,R,hA,hB,hC,hP,hD,hR,hDword,hPr,hmap,htail,hrows⟩ := hpre
  simpa only [hA,hB,hC,List.headD_cons] using hrows

def SixteenEarlierRows (a b c t n l : Nat) : Prop :=
  (a=10 ∧ b=1 ∧ c=6 ∧ t=0 ∧ n=12 ∧ l=9) ∨
  (a=11 ∧ b=3 ∧ c=8 ∧ t=1 ∧ n=17 ∧ l=14)

private theorem join_earlier_rows (a b c t n l r : Nat)
    (h40 : Phase40SixEightRows a b c)
    (h42 : SixteenEarlyFortyTwoRows l c t n r) :
    SixteenEarlierRows a b c t n l := by
  rcases h40 with h40 | h40 <;> rcases h42 with h42 | h42
  · exact Or.inl ⟨h40.1,h40.2.1,h40.2.2,h42.2.2.1,h42.2.2.2.1,h42.1⟩
  · omega
  · omega
  · exact Or.inr ⟨h40.1,h40.2.1,h40.2.2,h42.2.2.1,h42.2.2.2.1,h42.1⟩

abbrev SixteenThirteenPhase38Trace (Q : Nat → List Nat) : Prop :=
  Phase40SixEightSources (Q 39).tail.tail (Q 40).tail.tail (Q 41).tail.tail ∧
    SixteenEarlierRows ((Q 39).tail.tail.headD 0)
      ((Q 40).tail.tail.headD 0) ((Q 41).tail.tail.headD 0)
      (exitCarry (Q 41).tail.tail.tail.reverse 1)
      ((Q 42).tail.tail.headD 0) ((Q 43).tail.tail.headD 0)

/-- Every old raw producer remains first. All new rows concern the
literal double tails of the same Q, including the complete phase40 cut. -/
theorem seven_five_phase38_sources
    (Q : Nat → List Nat)
    (hOpening : SevenSevenOpeningFacts Q) (h40 : SevenPhase40Trace Q)
    (hNo : SevenSevenNoEightFacts
      (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail)
    (h37 : PhaseThirtySevenFortyTerminalTrace Q)
    (hW5 : (Q 45).tail.tail.headD 0=5) :
    (SevenSevenOpeningFacts Q ∧ SevenPhase40Trace Q ∧
      SevenSevenNoEightFacts (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧ SixteenThirteenPhase38Trace Q := by
  refine ⟨⟨hOpening,h40,hNo,h37⟩,?_⟩
  have hOpenFive : SevenSevenOpeningRows ((Q 43).tail.tail.headD 0)
      (exitCarry (Q 43).tail.tail.tail.reverse 0)
      ((Q 44).tail.tail.headD 0) (exitCarry (Q 44).tail.tail.reverse 0) 5 := by
    simpa only [hW5] using hOpening.1
  have hLheads := opening_five_heads ((Q 43).tail.tail.headD 0)
    (exitCarry (Q 43).tail.tail.tail.reverse 0)
    ((Q 44).tail.tail.headD 0) (exitCarry (Q 44).tail.tail.reverse 0) hOpenFive
  have hRows42 := no_eight_five_rows ((Q 43).tail.tail.headD 0)
    ((Q 41).tail.tail.headD 0) (exitCarry (Q 41).tail.tail.tail.reverse 1)
    ((Q 42).tail.tail.headD 0) (exitCarry (Q 42).tail.tail.reverse 0) hLheads hNo.1
  have hCactualHeads : (Q 41).tail.tail.headD 0=6 ∨
      (Q 41).tail.tail.headD 0=8 := by
    rcases hRows42 with h | h
    · exact Or.inl h.2.1
    · exact Or.inr h.2.1
  obtain ⟨A,B,C,hQ39,hAactual,hA,hAne,hAr,hQ40,hBword,hB,hBne,
    hQ41,hCactual,hC,hCne,hCf,hCr,hMap40,hCut40,hBC,hC4,hC14,hImp⟩ := h40
  have hAupper : A.headD 0≤13 := (phase39_eleven_six_head_upper Q A h37 hQ39).2
  have hCheads : C.headD 0=6 ∨ C.headD 0=8 := by
    simpa only [←hCactual] using hCactualHeads
  have hpre := (phase40_six_eight_complete_sources A B C hA hB hC hAne hCne
    hAr hAupper hBword hCut40 hCheads).2
  have hBactual : B=(Q 40).tail.tail := by
    simp only [hQ40,List.tail_cons]
  have hpreActual : Phase40SixEightSources
      (Q 39).tail.tail (Q 40).tail.tail (Q 41).tail.tail := by
    simpa only [hAactual,hBactual,hCactual] using hpre
  have hRows40 := phase40_source_rows (Q 39).tail.tail (Q 40).tail.tail
    (Q 41).tail.tail hpreActual
  exact ⟨hpreActual,join_earlier_rows ((Q 39).tail.tail.headD 0)
    ((Q 40).tail.tail.headD 0) ((Q 41).tail.tail.headD 0)
    (exitCarry (Q 41).tail.tail.tail.reverse 1) ((Q 42).tail.tail.headD 0)
    ((Q 43).tail.tail.headD 0) (exitCarry (Q 42).tail.tail.reverse 0) hRows40 hRows42⟩

/-- The selected t16 factor supplies the identical Q45 third coefficient. -/
theorem sixteen_thirteen_phase38_sources
    (Q : Nat → List Nat)
    (hOpening : SevenSevenOpeningFacts Q) (h44 : SixteenPhase44Trace Q)
    (h40 : SevenPhase40Trace Q)
    (hNo : SevenSevenNoEightFacts
      (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail)
    (h37 : PhaseThirtySevenFortyTerminalTrace Q)
    (h13 : (Q 45).tail.tail.tail.headD 0=13) :
    (SevenSevenOpeningFacts Q ∧ SixteenPhase44Trace Q ∧ SevenPhase40Trace Q ∧
      SevenSevenNoEightFacts (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧ SixteenThirteenPhase38Trace Q := by
  obtain ⟨M44,B44,V45,hQ44,hQ45,hM44,hB44,hMshape,hMap44,hCut44⟩ := h44.2 h13
  have hW5 : (Q 45).tail.tail.headD 0=5 := by
    simp only [hQ45,List.tail_cons,List.headD_cons]
  have hNew := seven_five_phase38_sources Q hOpening h40 hNo h37 hW5
  exact ⟨⟨hOpening,h44,h40,hNo,h37⟩,hNew.2⟩

/-- The complete earlier physical producers are literal conjuncts. -/
theorem returning_phase43_seven_eight_sixteen_earlier_preimages
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((  (((((
    (
    (
    (
    (((((((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenPreimageJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q ∧ SevenSevenEarlierTrace Q ∧
        SixteenPhase44Trace Q)) ∧
    ((((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
    (PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 45).tail.tail.tail.headD 0=13 → SixteenThirteenPhase38Trace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_sixteen_phase44 Q h hsix hp hk7 h8
  have hNo := returning_phase43_seven_seven_no_eight Q h hsix hp hk7
  have h37 := returning_phase37_forty_terminal_trace Q h
  refine ⟨hKeep,hNo,h37,?_⟩
  intro h11 hc1 ht16 ho13
  have hPhase44 : SixteenPhase44Trace Q := (hKeep.2 h11 hc1 ht16).2.2
  exact (sixteen_thirteen_phase38_sources Q hNo.1.1.2 hPhase44
    hNo.1.2.1 hNo.2 h37.2 ho13).2

/-- The complete earlier physical producers are literal conjuncts. -/
theorem returning_phase12_two_second9_seven_eight_sixteen_earlier_preimages
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((  (((((
    (
    (
    (
    (((((((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧
      SevenSevenOpeningFacts Q ∧ SevenEvenOpeningTrace Q ∧ SevenEightOpeningFacts Q) ∧ SevenEightFollowingHeadFacts Q) ∧
      SevenEightLeadingTrace Q ∧ SevenEightFollowingPortFacts Q) ∧
      (Q 49).tail.tail.headD 0≠13 ∧ (Q 49).tail.tail.headD 0≤12 ∧
      (Q 53).tail.tail.headD 0≠9 ∧ (Q 53).tail.tail.headD 0≠14 ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        exitCarry (Q 51).tail.tail.tail.reverse 1=0)) ∧
      ((Q 49).tail.tail.headD 0=10 →
        SevenEightTenFollowingTrace Q ∧ (Q 53).tail.tail.tail.headD 0≤4 ∧
          exitCarry (Q 53).tail.tail.tail.reverse 1=0)) ∧ SevenEightSixRemainingRowsFacts Q
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroFollowingTrace Q ∧
        (Q 49).tail.tail.tail.headD 0≤7 ∧ (Q 49).tail.tail.tail.tail≠[])
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenPhase48Trace Q ∧
        (Q 49).tail.tail.tail.headD 0=7 ∧ 9≤(Q 53).tail.tail.tail.headD 0)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=0 →
        SevenEightElevenZeroJointTrace Q ∧ False)
    ) ∧
      ((Q 49).tail.tail.headD 0=11 →
        exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
        (
    SevenEightLeadingTrace Q ∧ SevenEightSixRemainingRowsFacts Q ∧
      SevenEightElevenOneFollowingTrace Q ∧
      9≤(Q 49).tail.tail.tail.headD 0 ∧ (Q 49).tail.tail.tail.headD 0≤17 ∧
      (Q 49).tail.tail.tail.headD 0≠13 ∧
      4≤(Q 53).tail.tail.tail.headD 0 ∧ (Q 53).tail.tail.tail.headD 0≤13
        ) ∧ (
    SevenEightElevenOneFollowingTrace Q ∧ SevenEvenOpeningTrace Q ∧
      SevenEightOpeningFacts Q ∧ SevenEightElevenPhase48Trace Q
        ))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      ElevenOneThirteenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenPreimageJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      ElevenOneSixteenRemainingJoinedTrace Q ∧ SevenSevenEarlierTrace Q ∧
        SixteenPhase44Trace Q)) ∧
    ((((((SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
    (PhaseThirtyOneThirtyEightTrace Q ∧ PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 45).tail.tail.tail.headD 0=13 → SixteenThirteenPhase38Trace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_sixteen_phase44 Q h P hrow12 h9 hk7 h8
  have hNo := returning_phase12_two_second9_seven_seven_no_eight Q h P hrow12 h9 hk7
  have h37 := returning_phase37_forty_terminal_trace Q h
  refine ⟨hKeep,hNo,h37,?_⟩
  intro h11 hc1 ht16 ho13
  have hPhase44 : SixteenPhase44Trace Q := (hKeep.2 h11 hc1 ht16).2.2
  exact (sixteen_thirteen_phase38_sources Q hNo.1.1.2 hPhase44
    hNo.1.2.1 hNo.2 h37.2 ho13).2

#print axioms phase38_eleven_six_third_upper
#print axioms phase39_eleven_six_head_upper
#print axioms phase40_six_eight_complete_sources
#print axioms seven_five_phase38_sources
#print axioms sixteen_thirteen_phase38_sources
#print axioms returning_phase43_seven_eight_sixteen_earlier_preimages
#print axioms returning_phase12_two_second9_seven_eight_sixteen_earlier_preimages
end PhaseFortyThreeSevenEightSixteenEarlierPreimages
end UniformCapLeftTailDynamics
