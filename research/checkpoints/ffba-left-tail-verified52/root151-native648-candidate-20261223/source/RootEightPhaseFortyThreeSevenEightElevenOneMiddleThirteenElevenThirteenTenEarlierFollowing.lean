import P196.UniformCapLeftTailDynamics.RootEightPhaseThirtySixCommonInverseSources

/-! Complete following preimages for the actual u10 branch.
The same phase36 terminal4, phase38 scan, phase40 terminal10 和 phase42 terminal4
remain attached to the actual Q. Necessary restrictions only; native pending. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenSixZeroLateThirteen

open PhaseFortyThreeSevenEightElevenOneThirteen

open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows

open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneMiddlePreimages

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenEarlierFollowing

open PhaseFortyThreeSevenEightElevenOneMiddleActual
open PhaseFortyThreeSevenEightElevenOneMiddleTenEleven
open PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleRemaining
open PhaseFortyThreeSevenEightElevenOneSixteenPhaseFortyFour

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFollowing


open PhaseFortyThreeSevenEightElevenOneMiddleThirteenFourteenExclusion
open PhaseFortyThreeSevenPhaseFortySources PhaseFortyThreeSevenSevenNoEight
open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenEightSixteenTenSeventeen
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseThirtyEightFortyPrefix PhaseFortyThreeSevenSevenPreimages

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
open PhaseThirtyNinePrefixFilters PhaseThirtyEightZeroScanReverseObstruction
open PhaseEightSixteenPrefix

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPhase44ZeroHeads

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPhase42HeadResidues

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeHeads

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeForwardHeads
open ShiftedNinePadTwo

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeBoundaryHeads


open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSevenExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixSources
open PhaseEighteenPrefix

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeSixExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeExclusion

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenSources
open PhaseThirtySixPrefixBounds

open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenEarlierSources
open PhaseThirtySixCommonInverseSources

def TenEarlierNextRows (b t d e c z a : Nat) : Prop :=
  (b=5 ∧ t=12 ∧ d=3 ∧ e=1 ∧ c=8 ∧ a=13) ∨
  (b=5 ∧ t=12 ∧ d=4 ∧ e=0 ∧ c=9 ∧ z=0 ∧ a=14) ∨
  (b=5 ∧ t=12 ∧ d=8 ∧ e=0 ∧ c=17 ∧ a=13) ∨
  (b=5 ∧ t=12 ∧ d=8 ∧ e=1 ∧ c=18 ∧ a=14) ∨
  (b=5 ∧ t=12 ∧ d=9 ∧ e=0 ∧ c=9 ∧ z=0 ∧ a=14) ∨
  (b=14 ∧ t=16 ∧ d=13 ∧ e=1 ∧ c=8 ∧ a=13)

private theorem selected_phase36_head_bound (t : Nat)
    (ht : t=12 ∨ t=14 ∨ t=16) : (t-9)+10=t+1 := by
  rcases ht with rfl | rfl | rfl <;> decide

/-- The complete common terminal4 cut bounds the next actual target cell. -/
theorem phase36_eight_six_six_eight_twelve_following_head_bound
    (U D : List Nat) (t : Nat) (hU : bounded U)
    (ht : t=12 ∨ t=14 ∨ t=16) (hDne : D≠[])
    (hmap : phase18Prefix U=(8::6::6::8::12::t::D)++[4]) :
    D.headD 0≤t+1 := by
  obtain ⟨a0,a1,a2,a3,b,v,R,hUword,hR,hRne,ha0,ha1,ha2,ha3,hb,
    hvset,hbi,hvi,hbefore,hbeforeState,hcut,hstate,hquot⟩ :=
    phase36_eight_six_six_eight_twelve_continuation_sources U D t hU ht hmap
  have hu := prefix36_head_upper R (v/10) ((v+exitCarry R.reverse 0)%10)
    (t-9) hR hstate
  cases D with
  | nil => exact False.elim (hDne rfl)
  | cons d E =>
    simpa only [←hcut,List.cons_append,List.headD_cons,
      selected_phase36_head_bound t ht] using hu

private theorem ten_earlier_next_scalar
    (b t d e c z a : Nat)
    (hRows : TenEarlierInverseRows b t ((d+e)/10))
    (hd : d≤t+1) (he : e≤1) (hz : z≤1)
    (hc : c=(d+1)%10+(d+e)%10)
    (ha : a=(c+b/10)%10+(b+(c+z)/10)%10)
    (hA : a=13 ∨ a=14) :
    TenEarlierNextRows b t d e c z a := by
  have heSet : e=0 ∨ e=1 := by omega
  have hzSet : z=0 ∨ z=1 := by omega
  rcases hRows with ⟨rfl,rfl,hPort⟩ | ⟨rfl,rfl,hPort⟩
  · have hdSet : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨
        d=5 ∨ d=6 ∨ d=7 ∨ d=8 ∨ d=9 := by omega
    rcases hdSet with rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
      rcases heSet with rfl | rfl <;> rcases hzSet with rfl | rfl <;>
      rcases hA with rfl | rfl
    all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hc
    all_goals rcases hc with rfl
    all_goals (simp [TenEarlierNextRows] at hPort ha ⊢ <;>
      (first | decide | omega))
  · have hdSet : d=9 ∨ d=10 ∨ d=11 ∨ d=12 ∨ d=13 ∨
        d=14 ∨ d=15 ∨ d=16 ∨ d=17 := by omega
    rcases hdSet with rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl <;>
      rcases heSet with rfl | rfl <;> rcases hzSet with rfl | rfl <;>
      rcases hA with rfl | rfl
    all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hc
    all_goals rcases hc with rfl
    all_goals (simp [TenEarlierNextRows] at hPort ha ⊢ <;>
      (first | decide | omega))

/-- The next two words use the same source D and its actual reflected0 port.
The remaining source E may be empty; its full scan is kept unchanged. -/
theorem thirteen_ten_earlier_next_complete_sources
    (U C D B : List Nat) (a b t : Nat)
    (hU : bounded U) (hC : bounded C) (hD : bounded D) (hDne : D≠[])
    (hRows : TenEarlierInverseRows b t (exitCarry D.reverse 0))
    (hDf : exitCarry D 1=0)
    (hCword : C=N152CarrySeparation.NeutralRunInverse.aligned D 1 0)
    (hAcut : (a::B)=phase38Scan C (b/10)
      ((b+exitCarry C.reverse 0)%10))
    (hAset : a=13 ∨ a=14)
    (h36 : phase18Prefix U=(8::6::6::8::12::t::D)++[4]) :
    ∃ (d c : Nat) (E F : List Nat),
      D=d::E ∧ C=c::F ∧ bounded E ∧ bounded F ∧
      TenEarlierNextRows b t d (exitCarry E.reverse 0) c
        (exitCarry F.reverse 0) a ∧
      F=N152CarrySeparation.NeutralRunInverse.aligned E ((d+1)/10) 0 ∧
      exitCarry E ((d+1)/10)=0 ∧
      c=(d+1)%10+(d+exitCarry E.reverse 0)%10 ∧
      a=(c+b/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10 ∧
      B=phase38Scan F ((c+b/10)/10) ((c+exitCarry F.reverse 0)%10) ∧
      phase18Prefix U=(8::6::6::8::12::t::d::E)++[4] := by
  have ht : t=12 ∨ t=14 ∨ t=16 := by
    rcases hRows with h5 | h14
    · exact Or.inl h5.2.1
    · exact Or.inr (Or.inr h14.2.1)
  have hupper := phase36_eight_six_six_eight_twelve_following_head_bound
    U D t hU ht hDne h36
  obtain ⟨d,E,hDword⟩ := List.exists_cons_of_ne_nil hDne
  have hE : bounded E := fun x hx =>
    hD x (by rw [hDword]; exact List.mem_cons_of_mem d hx)
  have hd : d≤t+1 := by
    simpa only [hDword,List.headD_cons] using hupper
  have he : exitCarry E.reverse 0≤1 :=
    exit_bound E.reverse 0 (by decide)
      (fun x hx => hE x (List.mem_reverse.mp hx))
  let c := (d+1)%10+(d+exitCarry E.reverse 0)%10
  let F := N152CarrySeparation.NeutralRunInverse.aligned E ((d+1)/10) 0
  have hCshape : C=c::F := by
    simpa only [hDword,aligned_cons,c,F] using hCword
  have hF : bounded F := fun x hx =>
    hC x (by rw [hCshape]; exact List.mem_cons_of_mem c hx)
  have hz : exitCarry F.reverse 0≤1 :=
    exit_bound F.reverse 0 (by decide)
      (fun x hx => hF x (List.mem_reverse.mp hx))
  have hAshape : (a::B)=
      ((c+b/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10)::
        phase38Scan F ((c+b/10)/10) ((c+exitCarry F.reverse 0)%10) := by
    simpa only [hCshape,phase38_scan_cons,List.reverse_cons,exit_append,
      exitCarry] using hAcut
  have hAhead : a=(c+b/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10 := by
    simpa only [List.headD_cons] using congrArg (fun L : List Nat => L.headD 0) hAshape
  have hBcut : B=phase38Scan F ((c+b/10)/10)
      ((c+exitCarry F.reverse 0)%10) := by
    simpa only [List.tail_cons] using congrArg List.tail hAshape
  have hPorts : TenEarlierInverseRows b t ((d+exitCarry E.reverse 0)/10) := by
    simpa only [hDword,List.reverse_cons,exit_append,exitCarry] using hRows
  have hSelected := ten_earlier_next_scalar b t d (exitCarry E.reverse 0) c
    (exitCarry F.reverse 0) a hPorts hd he hz rfl hAhead hAset
  have hEf : exitCarry E ((d+1)/10)=0 := by
    simpa only [hDword,exitCarry] using hDf
  exact ⟨d,c,E,F,hDword,hCshape,hE,hF,hSelected,rfl,hEf,rfl,hAhead,hBcut,
    by simpa only [hDword] using h36⟩


/-- The complete earlier and later cuts share the actual suffix a::B of Q39. -/
def ThirteenTenEarlierFollowingFacts (Q : Nat → List Nat) : Prop :=
  ∃ (a b t d c g w : Nat) (B E F H X Z R : List Nat),
    ThirteenTenActualEarlierTrace Q (a::B) ∧
    Q 37=8::6::6::8::12::t::d::E ∧
    Q 38=(12::12::17::5::b::c::F)++[8] ∧
    Q 39=11::6::11::13::10::a::B ∧
    Q 40=2::14::3::8::2::g::H ∧
    Q 41=10::7::8::11::10::w::X ∧
    Q 42=1::15::17::3::2::Z ∧ Q 43=6::7::14::11::5::R ∧
    bounded B ∧ bounded E ∧ bounded F ∧ bounded H ∧
    bounded X ∧ bounded Z ∧ bounded R ∧
    B≠[] ∧ X≠[] ∧ R≠[] ∧
    ThirteenTenSourceRows a (exitCarry B.reverse 1) g
      (exitCarry H.reverse 1) w (exitCarry X.reverse 1) ∧
    TenEarlierNextRows b t d (exitCarry E.reverse 0) c
      (exitCarry F.reverse 0) a ∧
    F=N152CarrySeparation.NeutralRunInverse.aligned E ((d+1)/10) 0 ∧
    exitCarry E ((d+1)/10)=0 ∧
    H=N152CarrySeparation.NeutralRunInverse.aligned B 1 1 ∧
    Z=N152CarrySeparation.NeutralRunInverse.aligned (w::X) 1 1 ∧
    c::F=N152CarrySeparation.NeutralRunInverse.aligned (d::E) 1 0 ∧
    (a::B)=phase38Scan (c::F) (b/10)
      ((b+exitCarry (c::F).reverse 0)%10) ∧
    B=phase38Scan F ((c+b/10)/10) ((c+exitCarry F.reverse 0)%10) ∧
    a=(c+b/10)%10+(b+(c+exitCarry F.reverse 0)/10)%10 ∧
    c=(d+1)%10+(d+exitCarry E.reverse 0)%10 ∧
    (a+1)/10=1 ∧ exitCarry B 1=1 ∧
    exitCarry (a::B).reverse 1=1 ∧ exitCarry (w::X).reverse 1=1 ∧
    phase18Prefix (Q 36)=(8::6::6::8::12::t::d::E)++[4] ∧
    phase8Prefix (12::12::17::5::b::c::F) 8=
      11::6::11::13::10::a::B ∧
    N152CarrySeparation.NeutralRunInverse.aligned (6::6::8::12::t::d::E) 0 0=
      12::12::17::5::b::c::F ∧
    exitCarry (6::6::8::12::t::d::E) 0=0 ∧
    exitCarry (6::6::8::12::t::d::E).reverse 0=0 ∧
    elevenFollowingPhase40 8 (2::g::H)=(10::w::X)++[10] ∧
    elevenFollowingPhase40 2 (g::H)=(w::X)++[10] ∧
    elevenFollowingPhase40 g H=X++[10] ∧
    elevenFollowingPhase42 (2::Z)=(5::R)++[4]

theorem middle_thirteen_eleven_thirteen_ten_earlier_following_actual_sources
    (Q : Nat → List Nat) (hKeep : MiddleThirteenElevenThirteenTenEarlierTrace Q)
    (hTen : (Q 39).tail.tail.tail.tail.headD 0=10) :
    ThirteenTenEarlierFollowingFacts Q := by
  have hEarly : PhaseThirtyOneThirtyEightTrace Q := hKeep.2.1.1
  obtain ⟨hActual,hHeads⟩ := hKeep.1.2 hTen
  obtain ⟨a,g,w,i,p,B,H,X,D0,Z,R,hQ39,hQ40,hQ41,hQ42,hQ43,
    hB,hH,hX,hD0,hZ,hR,hBne,hXne,hRne,hi,hHword,hZword,
    hOldScan,hOldState,hLateRows,haInlet,hAf,hAr,hWr,h40eight,h40two,h40g,h42⟩ :=
    hActual
  have hAset : a=13 ∨ a=14 := by
    simpa only [hQ39,List.tail_cons,List.headD_cons] using hHeads
  have hEarlier := actual_phase39_thirteen_ten_earlier_sources
    Q hEarly hKeep.2.1.2 a B hBne hQ39
  have hEarlierFull := hEarlier
  obtain ⟨b,t,C,D,hQ37,hQ38,hQ39old,hC,hD,hCne,hDne,
    hEarlierRows,hDf,hCword,hAcut,hState,h36,h38,hAligned,hWholeF,hWholeR⟩ :=
    hEarlier
  obtain ⟨d,c,E,F,hDshape,hCshape,hE,hF,hNext,hFword,hEf,hChead,hAhead,hBcut,h36new⟩ :=
    thirteen_ten_earlier_next_complete_sources (Q 36) C D B a b t
      hEarly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hC hD hDne hEarlierRows hDf hCword hAcut hAset h36
  have hBf : exitCarry B 1=1 := by
    simpa only [exitCarry,haInlet] using hAf
  refine ⟨a,b,t,d,c,g,w,B,E,F,H,X,Z,R,hEarlierFull,?_,?_,hQ39,hQ40,hQ41,hQ42,hQ43,
    hB,hE,hF,hH,hX,hZ,hR,hBne,hXne,hRne,hLateRows,hNext,hFword,hEf,
    hHword,hZword,?_,?_,hBcut,hAhead,hChead,haInlet,hBf,hAr,hWr,
    h36new,?_,?_,?_,?_,h40eight,h40two,h40g,h42⟩
  · simpa only [hDshape] using hQ37
  · simpa only [hCshape] using hQ38
  · simpa only [hCshape,hDshape] using hCword
  · simpa only [hCshape] using hAcut
  · simpa only [hCshape] using h38
  · simpa only [hCshape,hDshape] using hAligned
  · simpa only [hDshape] using hWholeF
  · simpa only [hDshape] using hWholeR

abbrev MiddleThirteenElevenThirteenTenEarlierFollowingTrace
    (Q : Nat → List Nat) : Prop :=
  MiddleThirteenElevenThirteenTenEarlierTrace Q ∧
    ((Q 39).tail.tail.tail.tail.headD 0=10 →
      ThirteenTenEarlierFollowingFacts Q)

theorem middle_thirteen_eleven_thirteen_ten_earlier_following_sources
    (Q : Nat → List Nat) (hKeep : MiddleThirteenElevenThirteenTenEarlierTrace Q) :
    MiddleThirteenElevenThirteenTenEarlierFollowingTrace Q := by
  exact ⟨hKeep,middle_thirteen_eleven_thirteen_ten_earlier_following_actual_sources Q hKeep⟩

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_ten_earlier_following_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (
(
(((((((((((((
(
(
(
(
(
(
  ((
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
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q)
) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=10 →
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
        (Q 49).tail.tail.tail.headD 0=15)
  ) ∧ (
(((((PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail
  ) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q)) ∧
    (((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q ∧ MiddleThirteenElevenPhase44ZeroFacts Q))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenPhase42ResidueTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeForwardTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSevenExcludedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSixTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSixExcludedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeExcludedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenThirteenTenTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenThirteenTenEarlierTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenThirteenTenEarlierFollowingTrace Q) := by
  have hPrior := returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_ten_earlier_sources Q h hsix hp hk7 h8
  refine ⟨hPrior,?_⟩
  intro hThird hTail hTargets hThirteen hEleven
  exact middle_thirteen_eleven_thirteen_ten_earlier_following_sources Q
    (hPrior.2 hThird hTail hTargets hThirteen hEleven)

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_ten_earlier_following_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (
(
(((((((((((((
(
(
(
(
(
(
  ((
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
      ElevenOneThirteenJoinedTrace Q) ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleActualTrace Q)
) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=10 →
      ElevenOneMiddleActualTrace Q ∧ MiddleTenElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      ((ElevenOneMiddleRemainingTrace Q ∧ SevenSevenEarlierTrace Q) ∧
        MiddleThirteenFollowingTrace Q ∧ MiddleThirteenActualFollowingRows Q) ∧
        (Q 49).tail.tail.tail.headD 0=15)
  ) ∧ (
(((((SecondNineContinuationTrace Q ∧
      PhaseFortyThreeSevenLaterSources.SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenOpeningFacts Q) ∧
      SevenPhase40Trace Q ∧ SevenSevenPhase42PreimageTrace
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail) ∧
      SevenSevenNoEightFacts
        (Q 41).tail.tail (Q 42).tail.tail (Q 43).tail.tail
  ) ∧ (PhaseThirtyOneThirtyEightTrace Q ∧
      PhaseThirtySevenFortyTerminalTrace Q) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q)) ∧
    (((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenOpeningThirteenExcludedTrace Q ∧ MiddleThirteenElevenPhase44ZeroFacts Q))) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenPhase42ResidueTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeForwardTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSevenExcludedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSixTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeSixExcludedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenEighteenThreeExcludedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenThirteenTenTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenThirteenTenEarlierTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=13 →
      (Q 39).tail.tail.headD 0=11 →
      MiddleThirteenElevenThirteenTenEarlierFollowingTrace Q) := by
  have hPrior := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_ten_earlier_sources Q h P hrow12 h9 hk7 h8
  refine ⟨hPrior,?_⟩
  intro hThird hTail hTargets hThirteen hEleven
  exact middle_thirteen_eleven_thirteen_ten_earlier_following_sources Q
    (hPrior.2 hThird hTail hTargets hThirteen hEleven)

end PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenEarlierFollowing
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenEarlierFollowing.phase36_eight_six_six_eight_twelve_following_head_bound
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenEarlierFollowing.thirteen_ten_earlier_next_complete_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenEarlierFollowing.middle_thirteen_eleven_thirteen_ten_earlier_following_actual_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenEarlierFollowing.middle_thirteen_eleven_thirteen_ten_earlier_following_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenEarlierFollowing.returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_ten_earlier_following_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenEarlierFollowing.returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_thirteen_ten_earlier_following_sources
