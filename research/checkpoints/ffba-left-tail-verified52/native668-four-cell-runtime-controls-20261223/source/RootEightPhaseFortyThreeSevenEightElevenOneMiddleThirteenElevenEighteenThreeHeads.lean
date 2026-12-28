import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPhase42HeadResidues

/-! Same-Q phase39 fifth3 forces a correlated following source head and two
actual reverse outlets. Complete old physical parents and terminal cuts remain.
Source-only; independent review and native verification are pending. -/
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

namespace PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeHeads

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

private theorem opening_three_row_select (p u r f x w y : Nat)
    (hrows : ElevenOpeningRows p u r f x w y) (hu : u=3) :
    p=18 ∧ r=0 ∧ f=7 ∧ x=15 ∧ w=0 ∧ y=11 := by
  rcases hrows with h | h | h | h | h | h | h <;>
    rcases h with ⟨hp,hu',hr,hf,hx,hw,hy⟩ <;> omega

private theorem eighteen_three_head_scalar (a r s t g w : Nat)
    (ha : a≤18) (hr : r≤1) (hs : s≤1) (ht : t≤1)
    (hlower : 3≤a) (hquot : (a+r)/10=0)
    (hg : g=a%10+(a+r)%10)
    (hw : w=g%10+7+(g+s)/10)
    (hwquot : (w+t)/10=0) (hres : w%5≠3) :
    a=5 ∧ r=1 ∧ g=11 ∧ w=9 ∧ t=0 := by
  have ha9 : a≤9 := by omega
  have haRows : a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  have hrRows : r=0 ∨ r=1 := by omega
  have hsRows : s=0 ∨ s=1 := by omega
  have htRows : t=0 ∨ t=1 := by omega
  rcases haRows with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hrRows with rfl | rfl <;>
    rcases hsRows with rfl | rfl <;>
    rcases htRows with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hg <;>
    subst g <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hw <;>
    subst w <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hquot hwquot hres ⊢ <;>
    first | decide | omega

/-- The full excess18 residual at output3 has a following pad at least3.
The source after that cell may be empty; its complete final border remains. -/
theorem phase38_eighteen_three_following_lower
    (R A : List Nat) (hR : bounded R)
    (h38 : phase8Prefix R 8=11::6::11::18::3::A) :
    A≠[] ∧ 3≤A.headD 0 := by
  obtain ⟨B,i,p,hB,hi,hcut,hstate⟩ :=
    phase38_eleven_six_eleven_state R (18::3::A) hR
      (by intro hn; cases hn) h38
  obtain ⟨C,hC,hCr,hCword⟩ :=
    o17_scan_excess_ten_step B (3::A) i p 8 hB hi
      (by intro hn; cases hn) hstate hcut.symm
  have hCne : C≠[] := by
    intro hn
    have he : (0:Nat)=1 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hCr
    exact (by decide : (0:Nat)≠1) he
  obtain ⟨c,D,hCshape⟩ := List.exists_cons_of_ne_nil hCne
  have hc : c≤18 := hC c (by rw [hCshape]; exact List.mem_cons_self)
  have hD : bounded D := by
    intro q hq
    exact hC q (by rw [hCshape]; exact List.mem_cons_of_mem c hq)
  have hr : exitCarry D.reverse 0≤1 :=
    exit_bound D.reverse 0 (by decide)
      (fun q hq => hD q (List.mem_reverse.mp hq))
  have hquot : (c+exitCarry D.reverse 0)/10=1 := by
    simpa only [hCshape,List.reverse_cons,exit_append,exitCarry] using hCr
  have hmap : phase38Scan (c::D) 0 0=3::A := by
    simpa only [hCshape] using hCword.symm
  have he := List.cons.inj ((phase38_scan_cons c D 0 0).symm.trans hmap)
  have hmod : c%10=3 := by simpa only [Nat.add_zero] using he.1
  have hc13 : c=13 := by omega
  have hrmod : (13+exitCarry D.reverse 0)%10=3+exitCarry D.reverse 0 := by omega
  have hAword : A=phase38Scan D 1 (3+exitCarry D.reverse 0) := by
    simpa only [hc13,Nat.add_zero,Nat.reduceDiv,hrmod] using he.2.symm
  have hpad := o17_scan_head_lower D 1 (3+exitCarry D.reverse 0)
  have hAlower : 3≤A.headD 0 := by
    rw [←hAword] at hpad
    omega
  have hAne : A≠[] := by
    intro hn
    have hb : (3:Nat)≤0 := by
      simpa only [hn,List.headD_nil] using hAlower
    omega
  exact ⟨hAne,hAlower⟩

/-- After the genuine coefficient7, inlet17 has the same full residual
as inlet8, including the terminal4 source pad. -/
theorem eleven_phase40_seventeen_seven_factor (G : List Nat) (hG : bounded G) :
    elevenFollowingPhase40 17 (7::G)=15::elevenOpeningSevenTail G := by
  have hr : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
    (fun q hq => hG q (List.mem_reverse.mp hq))
  have hdiv : (7+exitCarry G.reverse 1)/10=0 := by omega
  have hmod : (7+exitCarry G.reverse 1)%10=7+exitCarry G.reverse 1 := by omega
  unfold elevenFollowingPhase40 elevenOpeningSevenTail
  rw [ffba_seven_eight_reverse_digits_cons 7 G 1]
  simp only [digits,exitCarry,List.reverse_cons,exit_append,hdiv,hmod,
    List.cons_append,List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,
    Nat.reduceMod,Nat.add_zero]

/-- The two full cuts and the actual phase42/44 residue restriction force
a correlated predecessor head and both reverse outlets on the same tails. -/
theorem phase38_phase40_eighteen_three_sources
    (R A G W : List Nat) (hR : bounded R) (hA : bounded A)
    (hG : bounded G) (hW : bounded W)
    (hAr : exitCarry A.reverse 1=0) (hWr : exitCarry W.reverse 1=0)
    (hGword : G=N152CarrySeparation.NeutralRunInverse.aligned A 0 1)
    (h38 : phase8Prefix R 8=11::6::11::18::3::A)
    (h40 : elevenFollowingPhase40 17 (7::G)=(15::W)++[10])
    (hres : W.headD 0%5≠3) :
    A≠[] ∧ A.headD 0=5 ∧ exitCarry A.tail.reverse 1=1 ∧
      G.headD 0=11 ∧ W.headD 0=9 ∧ exitCarry W.tail.reverse 1=0 := by
  have hAlow := phase38_eighteen_three_following_lower R A hR h38
  obtain ⟨a,B,hAshape⟩ := List.exists_cons_of_ne_nil hAlow.1
  have ha : a≤18 := hA a (by rw [hAshape]; exact List.mem_cons_self)
  have ha3 : 3≤a := by simpa only [hAshape,List.headD_cons] using hAlow.2
  have hB : bounded B := by
    intro q hq
    exact hA q (by rw [hAshape]; exact List.mem_cons_of_mem a hq)
  have hr : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun q hq => hB q (List.mem_reverse.mp hq))
  have hAquot : (a+exitCarry B.reverse 1)/10=0 := by
    simpa only [hAshape,List.reverse_cons,exit_append,exitCarry] using hAr
  let g := a%10+(a+exitCarry B.reverse 1)%10
  let C := N152CarrySeparation.NeutralRunInverse.aligned B (a/10) 1
  have hGshape : G=g::C := by
    simpa only [hAshape,N152CarrySeparation.NeutralRunInverse.aligned_cons,Nat.add_zero,g,C] using hGword
  have hC : bounded C := by
    intro q hq
    exact hG q (by rw [hGshape]; exact List.mem_cons_of_mem g hq)
  have hs : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
    (fun q hq => hC q (List.mem_reverse.mp hq))
  have hWne : W≠[] := by
    intro hn
    have he : (1:Nat)=0 := by
      simpa only [hn,List.reverse_nil,exitCarry] using hWr
    exact (by decide : (1:Nat)≠0) he
  obtain ⟨w,D,hWshape⟩ := List.exists_cons_of_ne_nil hWne
  have hD : bounded D := by
    intro q hq
    exact hW q (by rw [hWshape]; exact List.mem_cons_of_mem w hq)
  have ht : exitCarry D.reverse 1≤1 := exit_bound D.reverse 1 (by decide)
    (fun q hq => hD q (List.mem_reverse.mp hq))
  have hWquot : (w+exitCarry D.reverse 1)/10=0 := by
    simpa only [hWshape,List.reverse_cons,exit_append,exitCarry] using hWr
  have htail : elevenOpeningSevenTail G=W++[10] :=
    (List.cons.inj ((eleven_phase40_seventeen_seven_factor G hG).symm.trans h40)).2
  have hwhead : w=g%10+7+(g+exitCarry C.reverse 1)/10 := by
    simpa only [hGshape,hWshape,elevenOpeningSevenTail,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,exit_append,
      exitCarry,Nat.add_zero,Nat.add_assoc] using
      (congrArg (fun X : List Nat => X.headD 0) htail).symm
  have hwres : w%5≠3 := by simpa only [hWshape,List.headD_cons] using hres
  have hrow := eighteen_three_head_scalar a (exitCarry B.reverse 1)
    (exitCarry C.reverse 1) (exitCarry D.reverse 1) g w
    ha hr hs ht ha3 hAquot rfl hwhead hWquot hwres
  refine ⟨hAlow.1,?_⟩
  simpa only [hAshape,hGshape,hWshape,List.headD_cons,List.tail_cons] using hrow

abbrev MiddleThirteenElevenEighteenThreeTrace (Q : Nat → List Nat) : Prop :=
  MiddleThirteenElevenPhase42ResidueTrace Q ∧
  ((Q 39).tail.tail.tail.tail.headD 0=3 →
    (Q 39).tail.tail.tail.tail.tail≠[] ∧
    (Q 39).tail.tail.tail.tail.tail.headD 0=5 ∧
    exitCarry (Q 39).tail.tail.tail.tail.tail.tail.reverse 1=1 ∧
    (Q 40).tail.tail.tail.tail.tail.headD 0=11 ∧
    (Q 41).tail.tail.tail.tail.tail.headD 0=9 ∧
    exitCarry (Q 41).tail.tail.tail.tail.tail.tail.reverse 1=0)

/-- Every new fact concerns the original Q and its exact existing suffixes.
The complete phase42-residue parent is retained before case selection. -/
theorem middle_thirteen_eleven_eighteen_three_sources
    (Q : Nat → List Nat) (hKeep : MiddleThirteenElevenPhase42ResidueTrace Q) :
    MiddleThirteenElevenEighteenThreeTrace Q := by
  refine ⟨hKeep,?_⟩
  intro hThree
  have hOld : MiddleThirteenElevenOpeningTrace Q := hKeep.1.1.1
  obtain ⟨hJoined,h37,p,d,u,f,x,y,A,G,W,Z,R,hQ39,hQ40,hQ41,hQ42,hQ43,
    hA,hG,hW,hZ,hR,hRne,hGword,hZword,hRows,hHigh,hOpening,hupper,h40,h42⟩ := hOld
  have hu : u=3 := by
    simpa only [hQ39,List.tail_cons,List.headD_cons] using hThree
  have hSelected := opening_three_row_select p u (exitCarry A.reverse 1) f x
    (exitCarry W.reverse 1) y hOpening hu
  have hd : d=17 := by
    rcases hRows with h13 | h18
    · have hp13 := h13.1
      have hp18 := hSelected.1
      exact False.elim ((by decide : (13 : Nat) ≠ 18) (hp13.symm.trans hp18))
    · exact h18.2.2.1
  have hGselected : G=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 := by
    simpa only [hu,Nat.reduceAdd,Nat.reduceDiv] using hGword
  have h40selected : elevenFollowingPhase40 17 (7::G)=(15::W)++[10] := by
    simpa only [hd,hSelected.2.2.1,hSelected.2.2.2.1] using h40
  have hWres : W.headD 0%5≠3 := by
    simpa only [hQ41,List.tail_cons] using hKeep.2.2
  obtain ⟨T37,R38,L39,hQ37,hT37,hT37ne,hT37f,hT37r,hR38word,
    hR38,hQ38,hL39word,hL39,hQ39actual,hRest37⟩ := h37
  have hQ39selected : Q 39=11::6::11::18::3::A := by
    simpa only [hSelected.1,hu] using hQ39
  have h38 : phase8Prefix R38 8=11::6::11::18::3::A :=
    hL39word.symm.trans (hQ39actual.symm.trans hQ39selected)
  have hnew := phase38_phase40_eighteen_three_sources R38 A G W
    hR38 hA hG hW hSelected.2.1 hSelected.2.2.2.2.1
    hGselected h38 h40selected hWres
  simpa only [hQ39,hQ40,hQ41,List.tail_cons] using hnew

theorem returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((((((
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
      MiddleThirteenElevenEighteenThreeTrace Q) := by
  have old := returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_phase42_head_residues Q h hsix hp hk7 h8
  refine ⟨old,?_⟩
  intro h11 hr hMid h13 hEleven
  exact middle_thirteen_eleven_eighteen_three_sources Q
    (old.2 h11 hr hMid h13 hEleven)

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((((((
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
      MiddleThirteenElevenEighteenThreeTrace Q) := by
  have old := returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_phase42_head_residues Q h P hrow12 h9 hk7 h8
  refine ⟨old,?_⟩
  intro h11 hr hMid h13 hEleven
  exact middle_thirteen_eleven_eighteen_three_sources Q
    (old.2 h11 hr hMid h13 hEleven)

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeHeads.phase38_eighteen_three_following_lower
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeHeads.eleven_phase40_seventeen_seven_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeHeads.phase38_phase40_eighteen_three_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeHeads.middle_thirteen_eleven_eighteen_three_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeHeads.returning_phase43_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeHeads.returning_phase12_two_second9_seven_eight_eleven_one_middle_thirteen_eleven_eighteen_three

end PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeHeads
end UniformCapLeftTailDynamics
