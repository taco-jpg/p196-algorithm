import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenLateTenSources

/-! Same-word late-fifth10/sixth14 reduction. Source draft; native checking pending.
The full earlier trace and both previous physical returns remain.
The scalar port is forced high. Full phase40/42 terminal equations exclude a singleton B.
No global P196 conclusion is asserted. -/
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
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
open PhaseFortyThreeSevenEightElevenOneNineSeventeen
open PhaseFortyThreeSevenEightElevenOneSixteenRemaining
open PhaseFortyThreeSevenSixRefined PhaseFortyNineSevenNineExclusion
open PhaseFortyThreeTwoSameJ
open PhaseFortyThreeSevenEightSixteenEarlierPreimages
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyFour
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenPhaseFortyTwo
open PhaseFortyThreeSevenEightElevenOneMiddleSeventeenExclusion
open PhaseFortyThreeSevenEightElevenOneSixteenSeventeenExclusion
open PhaseFortyThreeSevenEightSeventeenExclusion
open PhaseFortyThreeSevenEightSixteenElevenFollowing
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenEighteenThreeExclusion
open PhaseFortyThreeSevenEightSixteenElevenThirteenSources
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenTenPredecessor
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpening
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenOpeningThirteenExclusion
open PhaseFortyThreeSevenEightSixteenElevenTenFifteenSources
open PhaseFortyThreeSevenEightSixteenLateOpeningSources
open PhaseFortyThreeSevenEightElevenOneSixteen
open PhaseFortyThreeSevenEightSixteenLateEarlierHeads
open PhaseFortyThreeSevenEightSixteenLateFifteenEightHeads
open PhaseFortyThreeSevenEightSixteenLateFifteenEightForced
open PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierNext
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenSources
open PhaseThirtyThreeTwelveCoupledTrace PhaseThirtyFourThirtySixCommonSources
open PhaseThirtyFourThirtySixFifthEighteen PhaseThirtyFourFifthEighteenPreimages
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseThirtyFourThirtyEightFifteenEightPrefixes
open PhaseEighteenPrefix PhaseThirtyTwoPrefix
open PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierSixteen
open PhaseThirtyThirtyEightFifteenEightExclusion PhaseTwentyEightPrefix
open PhaseFortyThreeSevenEightSixteenLateFifteenEightEarlierExclusion
open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenFifteenFollowing
open PhaseFortyThreeSevenEightSixteenLateFifteenThreeSources
open PhaseFortyThreeSevenEightSixteenLateFifteenThreeResidual
open PhaseThirtyThirtyEightFifteenThreeExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000



open PhaseFortyThreeSevenEightElevenOneMiddleThirteenElevenThirteenTenSources
open PhaseFortyThreeSevenEightSixteenLateFifteenExclusion


open PhaseFortyThreeSevenEightSixteenLateTenSources
namespace PhaseFortyThreeSevenEightSixteenLateTenFourteen

private theorem fourteen_high_scalar
    (b r d s q c t : Nat)
    (hb : b≤18) (hr : r≤1) (hs : s≤1) (ht : t≤1)
    (hBport : (b+r)/10=0)
    (hd : d=(b+1)%10+(b+r)%10)
    (hq : q=(d+s)/10)
    (hc : c=d%10+(9+q)%10)
    (hCport : (c+t)/10=0) :
    q=1 ∧ 4≤b ∧ b≤9 := by
  subst d
  subst q
  subst c
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  have hrCases : r=0 ∨ r=1 := by omega
  have hsCases : s=0 ∨ s=1 := by omega
  have htCases : t=0 ∨ t=1 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hrCases with rfl | rfl <;>
    rcases hsCases with rfl | rfl <;>
    rcases htCases with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      at hBport hCport ⊢ <;> (first | decide | omega)

theorem late_fourteen_phase40_high_port
    (B H C : List Nat)
    (hB : bounded B) (hH : bounded H) (hC : bounded C)
    (hBne : B≠[]) (hCne : C≠[])
    (hBr : exitCarry B.reverse 1=0)
    (hHword : H=N152CarrySeparation.NeutralRunInverse.aligned B 1 1)
    (hCr : exitCarry C.reverse 1=0)
    (h40 : elevenFollowingPhase40 9 H=C++[10]) :
    exitCarry H.reverse 1=1 ∧ 4≤B.headD 0 ∧ B.headD 0≤9 := by
  obtain ⟨b,D,hBword⟩ := List.exists_cons_of_ne_nil hBne
  obtain ⟨c,T,hCword⟩ := List.exists_cons_of_ne_nil hCne
  have hb : b≤18 := hB b (by rw [hBword]; exact List.mem_cons_self)
  have hD : bounded D := fun x hx => hB x (by
    rw [hBword]; exact List.mem_cons_of_mem b hx)
  have hT : bounded T := fun x hx => hC x (by
    rw [hCword]; exact List.mem_cons_of_mem c hx)
  have hr : exitCarry D.reverse 1≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have ht : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hbr : (b+exitCarry D.reverse 1)/10=0 := by
    simpa only [hBword,List.reverse_cons,exit_append,exitCarry] using hBr
  have hcr : (c+exitCarry T.reverse 1)/10=0 := by
    simpa only [hCword,List.reverse_cons,exit_append,exitCarry] using hCr
  let d := (b+1)%10+(b+exitCarry D.reverse 1)%10
  let K := N152CarrySeparation.NeutralRunInverse.aligned D ((b+1)/10) 1
  have hHshape : H=d::K := by
    simpa only [hBword,aligned_cons,d,K] using hHword
  have hK : bounded K := fun x hx => hH x (by
    rw [hHshape]; exact List.mem_cons_of_mem d hx)
  have hs : exitCarry K.reverse 1≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hq : exitCarry H.reverse 1=(d+exitCarry K.reverse 1)/10 := by
    simp only [hHshape,List.reverse_cons,exit_append,exitCarry]
  have hc : c=d%10+(9+exitCarry H.reverse 1)%10 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) h40
    simpa only [hHshape,hCword,elevenFollowingPhase40,digits,exitCarry,
      List.reverse_cons,exit_append,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.reduceDiv,Nat.add_zero] using hh.symm
  have hSelected := fourteen_high_scalar b (exitCarry D.reverse 1) d
    (exitCarry K.reverse 1) (exitCarry H.reverse 1) c (exitCarry T.reverse 1)
    hb hr hs ht hbr rfl hq hc hcr
  simpa only [hBword,List.headD_cons] using hSelected

private theorem fourteen_singleton_cells
    (b c : Nat) (hb : b≤18) (hBr : (b+1)/10=0)
    (h40 : elevenFollowingPhase40 9
      (N152CarrySeparation.NeutralRunInverse.aligned [b] 1 1)=[c,10]) :
    b=6 ∧ c=4 := by
  have hbCases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 := by omega
  rcases hbCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [N152CarrySeparation.NeutralRunInverse.aligned,
      elevenFollowingPhase40,digits,exitCarry,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.append_nil,
      List.cons_append,List.singleton_append,List.zipWith_cons_cons,
      List.zipWith_nil_left,List.cons.injEq,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      at hBr h40 ⊢ <;> omega

theorem late_fourteen_tail_nonempty
    (B H C Z R : List Nat)
    (hB : bounded B) (hBne : B≠[]) (hCne : C≠[])
    (hBr : exitCarry B.reverse 1=0)
    (hHword : H=N152CarrySeparation.NeutralRunInverse.aligned B 1 1)
    (hZword : Z=N152CarrySeparation.NeutralRunInverse.aligned (12::C) 1 1)
    (h40 : elevenFollowingPhase40 9 H=C++[10])
    (h42 : elevenFollowingPhase42 (2::Z)=(5::R)++[4]) :
    B.tail≠[] := by
  intro hTail
  obtain ⟨b,D,hBword⟩ := List.exists_cons_of_ne_nil hBne
  have hDnil : D=[] := by simpa only [hBword,List.tail_cons] using hTail
  have hBs : B=[b] := by simpa only [hDnil] using hBword
  have hb : b≤18 := hB b (by rw [hBs]; exact List.mem_cons_self)
  have hbr : (b+1)/10=0 := by
    simpa only [hBs,List.reverse_cons,List.reverse_nil,List.nil_append,exitCarry] using hBr
  have hlen := congrArg List.length h40
  simp only [thirteen_ten_phase40_length,hHword,hBs,
    PhaseFourteenThirtySmallOnePrefixInverse.aligned_length,
    List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] at hlen
  have hClen : C.length=1 := by omega
  obtain ⟨c,T,hCword⟩ := List.exists_cons_of_ne_nil hCne
  have hTlen : T.length=0 := by
    have hh : (c::T).length=1 := by simpa only [hCword] using hClen
    simp only [List.length_cons] at hh
    omega
  have hTnil : T=[] := List.length_eq_zero.mp hTlen
  have hCs : C=[c] := by simpa only [hTnil] using hCword
  have h40s : elevenFollowingPhase40 9
      (N152CarrySeparation.NeutralRunInverse.aligned [b] 1 1)=[c,10] := by
    simpa only [hHword,hBs,hCs,List.cons_append,List.nil_append] using h40
  have hCells := fourteen_singleton_cells b c hb hbr h40s
  have hZs : Z=[5,10] := by
    simpa only [hCs,hCells.2,N152CarrySeparation.NeutralRunInverse.aligned,
      digits,exitCarry,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.append_nil,List.cons_append,List.singleton_append,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hZword
  have hh := congrArg (fun X : List Nat => X.reverse.headD 0) h42
  have hbad : (3:Nat)=4 := by
    simpa only [hZs,elevenFollowingPhase42,digits,exitCarry,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.append_nil,List.cons_append,List.singleton_append,List.zipWith_cons_cons,
      List.zipWith_nil_left,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using hh
  exact (by decide : (3:Nat)≠4) hbad

def LateFourteenActual (Q : Nat → List Nat) : Prop :=
  ∃ (B H C Z R E V : List Nat),
    Q 39=11::6::11::13::10::14::B ∧
    Q 40=2::14::3::8::2::9::H ∧
    Q 41=10::7::8::11::10::12::C ∧
    Q 42=1::15::17::3::2::Z ∧
    Q 43=6::7::14::11::5::R ∧
    Q 44=12::15::9::3::11::E ∧ Q 45=8::9::5::13::5::V ∧
    4≤B.headD 0 ∧ B.headD 0≤9 ∧ B.tail≠[] ∧
    exitCarry H.reverse 1=1 ∧ Z.headD 0=5 ∧ R.headD 0=7 ∧
    exitCarry R.tail.reverse 0=1 ∧ E.headD 0=15 ∧ V.headD 0=8

abbrev SixteenElevenLateTenFourteenTrace (Q : Nat → List Nat) : Prop :=
  SixteenElevenLateTenSourceTrace Q ∧ LateFourteenActual Q

theorem late_ten_fourteen_actual
    (Q : Nat → List Nat) (hTrace : SixteenElevenLateTenSourceTrace Q)
    (h14 : (Q 39).tail.tail.tail.tail.tail.headD 0=14) :
    SixteenElevenLateTenFourteenTrace Q := by
  have hKeep := hTrace
  obtain ⟨a,g,w,B,H,C,Z,R,E,V,h39,h40,h41,h42,h43,h44,h45,
    hB,hH,hC,hZ,hR,hE,hV,hBne,hCne,hRne,hVne,hCzero,hAr,hWr,
    hHword,hZword,h40full,h40middle,h40tail,h42cut,hEword,h44cut,
    hR0,hRr,hV0,hVr,hqbound,hSourceRows,hRows,hLateRows⟩ := hTrace.2.2
  have ha14 : a=14 := by
    simpa only [h39,List.tail_cons,List.headD_cons] using h14
  have hCase : exitCarry B.reverse 1=0 ∧ g=9 ∧ w=11+exitCarry H.reverse 1 := by
    rcases hRows with h13row | h14row
    · have hh := h13row.1
      omega
    · exact h14row.2
  have h409 : elevenFollowingPhase40 9 H=C++[10] := by
    simpa only [hCase.2.1] using h40tail
  have hHigh := late_fourteen_phase40_high_port B H C hB hH hC
    hBne hCne hCase.1 hHword hCzero h409
  have hw12 : w=12 := by
    have hh := hCase.2.2
    have hq1 := hHigh.1
    omega
  have hZ12 : Z=N152CarrySeparation.NeutralRunInverse.aligned (12::C) 1 1 := by
    simpa only [hw12] using hZword
  have hTail := late_fourteen_tail_nonempty B H C Z R hB hBne hCne
    hCase.1 hHword hZ12 h409 h42cut
  have hLate : Z.headD 0=5 ∧ R.headD 0=7 ∧
      exitCarry R.tail.reverse 0=1 ∧ E.headD 0=15 ∧ V.headD 0=8 := by
    rcases hLateRows with h0 | h1 | h2 | h3
    · have hh := h0.1
      omega
    · have hh := h1.1
      omega
    · have hh := h2.1
      omega
    · exact h3.2
  have h39new : Q 39=11::6::11::13::10::14::B := by
    simpa only [ha14] using h39
  have h40new : Q 40=2::14::3::8::2::9::H := by
    simpa only [hCase.2.1] using h40
  have h41new : Q 41=10::7::8::11::10::12::C := by
    simpa only [hw12] using h41
  exact ⟨hKeep,B,H,C,Z,R,E,V,h39new,h40new,h41new,h42,h43,h44,h45,
    hHigh.2.1,hHigh.2.2,hTail,hHigh.1,hLate⟩

theorem returning_sixteen_late_ten_fourteen_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hTrace : SixteenElevenLateEarlierTrace Q)
    (h14 : (Q 39).tail.tail.tail.tail.tail.headD 0=14) :
    SixteenElevenLateTenFourteenTrace Q := by
  exact late_ten_fourteen_actual Q
    (returning_sixteen_late_ten_source_split Q h hTrace) h14

theorem returning_phase43_seven_eight_sixteen_eleven_late_ten_fourteen_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (    (   (
(
(
((((
(
((((  (((((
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
      (Q 45).tail.tail.tail.headD 0=13 → SixteenThirteenPhase38Trace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenThirteenOnlyTrace Q)) ∧ (Q 45).tail.tail.tail.headD 0≠17
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenThirteenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenTenFifteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateEarlierTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=8 →
      SixteenFifteenEightEarlierSixteenTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=8 → False)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      SixteenElevenLateFifteenThreeTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      SixteenElevenLateFifthTenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateTenSourceTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=14 →
      SixteenElevenLateTenFourteenTrace Q) := by
  have hKeep := returning_phase43_seven_eight_sixteen_eleven_late_ten_source_split Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16 h39 h14
  exact late_ten_fourteen_actual Q (hKeep.2 h11 hone h16 h39) h14

theorem returning_phase12_two_second9_seven_eight_sixteen_eleven_late_ten_fourteen_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (    (   (
(
(
((((
(
((((  (((((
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
      (Q 45).tail.tail.tail.headD 0=13 → SixteenThirteenPhase38Trace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 → SixteenThirteenOnlyTrace Q)) ∧ (Q 45).tail.tail.tail.headD 0≠17
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenThirteenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenTenFifteenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateOpeningTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateEarlierTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=8 →
      SixteenFifteenEightEarlierSixteenTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=8 → False)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.headD 0=15 →
      SixteenElevenLateFifteenThreeTrace Q)
    ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      SixteenElevenLateFifthTenTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateTenSourceTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      (Q 39).tail.tail.headD 0=11 →
      (Q 39).tail.tail.tail.tail.tail.headD 0=14 →
      SixteenElevenLateTenFourteenTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_sixteen_eleven_late_ten_source_split Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16 h39 h14
  exact late_ten_fourteen_actual Q (hKeep.2 h11 hone h16 h39) h14

#print axioms late_fourteen_phase40_high_port
#print axioms late_fourteen_tail_nonempty
#print axioms late_ten_fourteen_actual
#print axioms returning_sixteen_late_ten_fourteen_sources
#print axioms returning_phase43_seven_eight_sixteen_eleven_late_ten_fourteen_sources
#print axioms returning_phase12_two_second9_seven_eight_sixteen_eleven_late_ten_fourteen_sources
end PhaseFortyThreeSevenEightSixteenLateTenFourteen
end UniformCapLeftTailDynamics
