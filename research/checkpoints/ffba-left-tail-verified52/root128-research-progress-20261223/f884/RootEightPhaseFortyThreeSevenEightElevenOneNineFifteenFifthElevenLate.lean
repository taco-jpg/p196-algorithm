import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineFifteenFifthEleven

/-! Correlated late heads and reflected outlets for the same actual fifth11 suffix.
The full inherited phase48/50/52/54/56 maps and both physical parents remain. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources
open PhaseFortyThreeSevenEightElevenOneNine
open PhaseFortyThreeSevenEightElevenOneNineFifteen
open PhaseFortyThreeSevenEightElevenOneNineFifteenTerminal
open PhaseFortyThreeSevenEightElevenOneNineFifteenPhaseFortyFour
open PhaseFortyThreeSevenEightElevenOneNineFifteenFollowing
open PhaseFortyThreeTwoSameJ PhaseFortyNineSevenNineExclusion
open PhaseFiftyFourTrailingRaw PhaseFortyThreeThreeTrailingSources
open PhaseFortyThreeSevenEightFollowingSources
open PhaseFortyThreeSevenSixReverseZero PhaseFortyThreeSevenSevenSameJ
open PhaseFortyThreeSevenSevenSixtySources PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeSevenSixZeroLateHeads
open PhaseFortyThreeSevenEightTwelveBound PhaseFortyThreeSevenEightTenFollowing
open PhaseFortyThreeSevenSixZeroLateRepeated PhaseFortyThreeSevenEightSixRemainingRows
open PhaseFortyThreeSevenSixZeroLateEleven
open PhaseFortyThreeSevenEightElevenZeroFollowing
open PhaseFortyThreeSevenEightElevenZeroLower PhaseFortyThreeSevenEightElevenZeroExclusion
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
open PhaseFortyThreeSevenEightElevenOneNineSeventeen
open PhaseFortyThreeSevenEightElevenOneSixteenPreimages
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

open PhaseFortyThreeSevenEightElevenOneNineFifteenLatePorts
open PhaseFortyThreeSevenEightElevenOneNineFifteenLateZero
open PhaseFortyThreeSevenEightElevenOneNineFifteenFollowingZero
open PhaseFortyThreeSevenEightElevenOneNineFifteenFifthEleven
namespace PhaseFortyThreeSevenEightElevenOneNineFifteenFifthElevenLate

/-- The full phase54 cut and the actual zero outlet exclude these two
source heads, including every empty boundary through the head premise. -/
theorem seven_two_zero_target_not_eight_nine
    (N D : List Nat) (hN : bounded N) (hD : bounded D)
    (hDr : exitCarry D.reverse 0=0)
    (hmap : phase54ElevenFollowingResidual 7 (2::N)=9::D)
    (hHeads : N.headD 0=8 ∨ N.headD 0=9) : False := by
  have hNne : N≠[] := by
    intro hn
    have hh : (0:Nat)=8 ∨ (0:Nat)=9 := by
      simpa only [hn,List.headD_nil] using hHeads
    rcases hh with h8 | h9
    · exact (by decide : (0:Nat)≠8) h8
    · exact (by decide : (0:Nat)≠9) h9
  obtain ⟨n,A,hNword⟩ := List.exists_cons_of_ne_nil hNne
  have hn : n=8 ∨ n=9 := by
    simpa only [hNword,List.headD_cons] using hHeads
  have hnlo : 8≤n := by
    rcases hn with rfl | rfl <;> decide
  have hnlt : n<10 := by
    rcases hn with rfl | rfl <;> decide
  have hNr : exitCarry N.reverse 0≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hfactor := ffba_t9_following_zero_seven_two_factor N hNr
  have hCut : List.zipWith (·+·) (digits N 0++[2+exitCarry N 0])
      ((2+exitCarry N.reverse 0)::(digits N.reverse 0).reverse)=D :=
    (List.cons.inj (hfactor.symm.trans hmap)).2
  have hDhead : n+(2+exitCarry N.reverse 0)=D.headD 0 := by
    have hh := congrArg (fun P : List Nat => P.headD 0) hCut
    simpa only [hNword,digits,List.cons_append,List.zipWith_cons_cons,
      List.headD_cons,Nat.add_zero,Nat.mod_eq_of_lt hnlt] using hh
  have hDlo : 10≤D.headD 0 := by
    have hbase : 10≤n+2 := Nat.add_le_add_right hnlo 2
    have hh := Nat.le_trans hbase (Nat.le_add_right (n+2) (exitCarry N.reverse 0))
    simpa only [Nat.add_assoc,hDhead] using hh
  have hDne : D≠[] := by
    intro hn
    have hbad : (10:Nat)≤0 := by simpa only [hn,List.headD_nil] using hDlo
    exact (by decide : ¬((10:Nat)≤0)) hbad
  have hBad : (D.headD 0+exitCarry D.tail.reverse 0)/10=0 :=
    (ffba_seven_even_reverse_head D 0 hDne).symm.trans hDr
  exact ffba_t9_following_zero_high_reverse _ _ hDlo hBad

theorem ten_late_zero_thirteen_following_reverse_zero
    (G V B Z : List Nat) (hSources : TenLateZeroSources G V B Z)
    (hG : bounded G) (hGhead : G.headD 0=13) :
    exitCarry G.tail.reverse 1=0 := by
  obtain ⟨N,D,X,K,hVword,hBword,hNdef,hXdef,hN,hD,hX,hK,
    hDr0,hXr0,h54,hZword,hKne,hKhead,h56⟩ := hSources
  have hGne : G≠[] := by
    intro hn
    have hh : (0:Nat)=13 := by simpa only [hn,List.headD_nil] using hGhead
    exact (by decide : (0:Nat)≠13) hh
  obtain ⟨g,A,hGword0⟩ := List.exists_cons_of_ne_nil hGne
  have hg13 : g=13 := by simpa only [hGword0,List.headD_cons] using hGhead
  have hGword : G=13::A := by simpa only [hg13] using hGword0
  have hA : bounded A := by
    intro x hx
    exact hG x (by rw [hGword]; exact List.mem_cons_of_mem 13 hx)
  have hAr : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  rcases ffba_t9_zero_bit_cases _ hAr with h0 | h1
  · simpa only [hGword,List.tail_cons] using h0
  · have hNword : N=8::aligned A 1 1 := by
      simpa only [hGword,aligned_cons,h1,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] using hNdef
    have hNhead : N.headD 0=8 := by simp only [hNword,List.headD_cons]
    exact False.elim
      (seven_two_zero_target_not_eight_nine N D hN hD hDr0 h54 (Or.inl hNhead))

theorem ten_late_zero_fourteen_following_reverse_one
    (G V B Z : List Nat) (hSources : TenLateZeroSources G V B Z)
    (hG : bounded G) (hGhead : G.headD 0=14) :
    exitCarry G.tail.reverse 1=1 := by
  obtain ⟨N,D,X,K,hVword,hBword,hNdef,hXdef,hN,hD,hX,hK,
    hDr0,hXr0,h54,hZword,hKne,hKhead,h56⟩ := hSources
  have hGne : G≠[] := by
    intro hn
    have hh : (0:Nat)=14 := by simpa only [hn,List.headD_nil] using hGhead
    exact (by decide : (0:Nat)≠14) hh
  obtain ⟨g,A,hGword0⟩ := List.exists_cons_of_ne_nil hGne
  have hg14 : g=14 := by simpa only [hGword0,List.headD_cons] using hGhead
  have hGword : G=14::A := by simpa only [hg14] using hGword0
  have hA : bounded A := by
    intro x hx
    exact hG x (by rw [hGword]; exact List.mem_cons_of_mem 14 hx)
  have hAr : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  rcases ffba_t9_zero_bit_cases _ hAr with h0 | h1
  · have hNword : N=9::aligned A 1 1 := by
      simpa only [hGword,aligned_cons,h0,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod] using hNdef
    have hNhead : N.headD 0=9 := by simp only [hNword,List.headD_cons]
    exact False.elim
      (seven_two_zero_target_not_eight_nine N D hN hD hDr0 h54 (Or.inr hNhead))
  · simpa only [hGword,List.tail_cons] using h1

/-- The same phase50/52 words turn the actual fifth11/zero-following
source into a pair of late heads with their identical inner carry. -/
theorem eleven_zero_source_late_heads
    (E D C F H : List Nat)
    (hE : bounded E) (hD : bounded D) (hC : bounded C) (hF : bounded F)
    (hEne : E≠[]) (hCne : C≠[]) (hHne : H≠[])
    (hEhead : E.headD 0=11) (hEtail : exitCarry E.tail.reverse 0=0)
    (hDdef : D=aligned E 1 0) (hFdef : F=aligned C 0 1)
    (h50 : ninePhase50Tail D=C++[16]) (h52 : ninePhase52Tail F=H++[10]) :
    C.headD 0=3 ∧
      F.headD 0=6+exitCarry C.tail.reverse 1 ∧
      H.headD 0=13+exitCarry C.tail.reverse 1 := by
  obtain ⟨e,A,hEword0⟩ := List.exists_cons_of_ne_nil hEne
  have he11 : e=11 := by simpa only [hEword0,List.headD_cons] using hEhead
  have hEword : E=11::A := by simpa only [he11] using hEword0
  have hAr0 : exitCarry A.reverse 0=0 := by
    simpa only [hEword,List.tail_cons] using hEtail
  have hDword : D=3::aligned A 1 0 := by
    simpa only [hEword,aligned_cons,hAr0,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hDdef
  have hDne : D≠[] := by intro hn; rw [hDword] at hn; cases hn
  have hDhead : D.headD 0=3 := by simp only [hDword,List.headD_cons]
  have hDr0 : exitCarry D.reverse 0=0 :=
    (ffba_seven_even_reverse_head D 0 hDne).trans
      (ffba_t9_late_small_reverse_scalar _ _
        (by simpa only [hDhead] using (by decide : (3:Nat)≤8))
        (ffba_seven_even_tail_bound D 0 hD (by decide)))
  have hChead : C.headD 0=3 := by
    have hh := ffba_seven_even_padded_head D C 0 0 (exitCarry D.reverse 0)
      (8+exitCarry D 0) 16 hDne hCne h50
    simpa only [hDhead,hDr0,Nat.add_zero,Nat.reduceMod] using hh.symm
  have hq : exitCarry C.tail.reverse 1≤1 :=
    ffba_seven_even_tail_bound C 1 hC (by decide)
  have hFhead : F.headD 0=6+exitCarry C.tail.reverse 1 := by
    have hh := ffba_seven_even_aligned_head C F 0 1 hCne hFdef
    rcases ffba_t9_zero_bit_cases _ hq with h0 | h1
    · simpa only [hChead,h0,Nat.reduceAdd,Nat.reduceMod] using hh
    · simpa only [hChead,h1,Nat.reduceAdd,Nat.reduceMod] using hh
  have hFlo : 6≤F.headD 0 := by
    simpa only [hFhead] using Nat.le_add_right 6 (exitCarry C.tail.reverse 1)
  have hFhi : F.headD 0≤7 := by
    simpa only [hFhead] using Nat.add_le_add_left hq 6
  have hFne : F≠[] := by
    intro hn
    have hh : (6:Nat)≤0 := by simpa only [hn,List.headD_nil] using hFlo
    exact (by decide : ¬((6:Nat)≤0)) hh
  have hFr0 : exitCarry F.reverse 1=0 :=
    (ffba_seven_even_reverse_head F 1 hFne).trans
      (ffba_t9_late_small_reverse_scalar _ _
        (Nat.le_trans hFhi (by decide : (7:Nat)≤8))
        (ffba_seven_even_tail_bound F 1 hF (by decide)))
  have hFmod : F.headD 0%10=F.headD 0 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hFhi (by decide : (7:Nat)<10))
  have hHbase : H.headD 0=F.headD 0+7 := by
    have hh := ffba_seven_even_padded_head F H 0 1 (7+exitCarry F.reverse 1)
      (4+exitCarry F 0) 10 hFne hHne h52
    simpa only [hFr0,Nat.add_zero,hFmod] using hh.symm
  have hHhead : H.headD 0=13+exitCarry C.tail.reverse 1 := by
    rcases ffba_t9_zero_bit_cases _ hq with h0 | h1
    · simpa only [hFhead,h0,Nat.reduceAdd] using hHbase
    · simpa only [hFhead,h1,Nat.reduceAdd] using hHbase
  exact ⟨hChead,hFhead,hHhead⟩

abbrev NineFifteenFifthElevenLateTrace (Q : Nat → List Nat) : Prop :=
  NineFifteenFifthElevenTrace Q ∧
    (Q 51).tail.tail.tail.tail.headD 0=3 ∧
    (Q 52).tail.tail.tail.tail.headD 0=
      6+exitCarry (Q 51).tail.tail.tail.tail.tail.reverse 1 ∧
    (Q 53).tail.tail.tail.tail.headD 0=
      13+exitCarry (Q 51).tail.tail.tail.tail.tail.reverse 1 ∧
    exitCarry (Q 53).tail.tail.tail.tail.tail.reverse 1=
      exitCarry (Q 51).tail.tail.tail.tail.tail.reverse 1

theorem nine_fifteen_fifth_eleven_late
    (Q : Nat → List Nat) (hFifth : NineFifteenFifthElevenTrace Q) :
    NineFifteenFifthElevenLateTrace Q := by
  have hKeep := hFifth
  have hJoin := hFifth.1.1.2.1
  have hLate := eleven_one_nine_late_zero_sources Q hJoin
  obtain ⟨E,D,C,F,H,h49,h50,h51,h52,h53,hDdef,hFdef,hE,hD,hC,hF,hH,
    hEne,hDne,hCne,hFne,hHne,hEf,hEr,hCf,hCr,hHf,hHr,
    hDE,hCD,hFC,hHF,h50full,h50cut,h52full,h52cut⟩ := hJoin.2.2
  have hEhead : E.headD 0=11 := by
    simpa only [h49,List.tail_cons] using hFifth.2
  have hEtail : exitCarry E.tail.reverse 0=0 := by
    simpa only [h49,List.tail_cons] using hFifth.1.2
  have hHeads := eleven_zero_source_late_heads E D C F H hE hD hC hF
    hEne hCne hHne hEhead hEtail hDdef hFdef h50cut h52cut
  obtain ⟨hJoinKeep,V,B,hFull,hZero⟩ := hLate
  have hZeroH : TenLateZeroSources H V B (Q 57) := by
    simpa only [h53,List.tail_cons] using hZero
  have hq : exitCarry C.tail.reverse 1≤1 :=
    ffba_seven_even_tail_bound C 1 hC (by decide)
  have hHport : exitCarry H.tail.reverse 1=exitCarry C.tail.reverse 1 := by
    rcases ffba_t9_zero_bit_cases _ hq with h0 | h1
    · have h13 : H.headD 0=13 := by
        simpa only [h0,Nat.add_zero] using hHeads.2.2
      have hh := ten_late_zero_thirteen_following_reverse_zero
        H V B (Q 57) hZeroH hH h13
      simpa only [h0] using hh
    · have h14 : H.headD 0=14 := by
        simpa only [h1,Nat.reduceAdd] using hHeads.2.2
      have hh := ten_late_zero_fourteen_following_reverse_one
        H V B (Q 57) hZeroH hH h14
      simpa only [h1] using hh
  refine ⟨hKeep,?_,?_,?_,?_⟩
  · simpa only [h51,List.tail_cons] using hHeads.1
  · simpa only [h51,h52,List.tail_cons] using hHeads.2.1
  · simpa only [h51,h53,List.tail_cons] using hHeads.2.2
  · simpa only [h51,h53,List.tail_cons] using hHport

theorem returning_phase43_seven_eight_eleven_one_nine_fifteen_fifth_eleven_late
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
(
(
  (
  (((  (  (  (  ((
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
      (Q 49).tail.tail.tail.headD 0=9 → ElevenOneNineJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
          (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
          NinePhase46ActualRows Q) ∧
          (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
    (((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
      (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
      NinePhase46ActualRows Q) ∧
      (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q) ∧
      NineFifteenBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenTerminalTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPhase44LeadingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingOneTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingZeroTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenLateTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_nine_fifteen_fifth_eleven Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  exact nine_fifteen_fifth_eleven_late Q (hKeep.2 h11 hone ht9 h15)

theorem returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_fifth_eleven_late
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (
(
(
  (
  (((  (  (  (  ((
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
      (Q 49).tail.tail.tail.headD 0=9 → ElevenOneNineJoinedTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      ((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
          (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
          NinePhase46ActualRows Q) ∧
          (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
    (((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
      (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
      NinePhase46ActualRows Q) ∧
      (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q) ∧
      NineFifteenBoundaryTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenTerminalTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenPhase44LeadingTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingOneTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFollowingZeroTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenTrace Q)
  ) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=9 →
      (Q 45).tail.tail.tail.headD 0=15 →
      NineFifteenFifthElevenLateTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_fifth_eleven Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9 h15
  exact nine_fifteen_fifth_eleven_late Q (hKeep.2 h11 hone ht9 h15)

#print axioms seven_two_zero_target_not_eight_nine
#print axioms ten_late_zero_thirteen_following_reverse_zero
#print axioms ten_late_zero_fourteen_following_reverse_one
#print axioms eleven_zero_source_late_heads
#print axioms nine_fifteen_fifth_eleven_late
#print axioms returning_phase43_seven_eight_eleven_one_nine_fifteen_fifth_eleven_late
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_nine_fifteen_fifth_eleven_late
end PhaseFortyThreeSevenEightElevenOneNineFifteenFifthElevenLate
end UniformCapLeftTailDynamics
