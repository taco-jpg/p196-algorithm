import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenElevenFollowingSix
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightZeroTwelveTenFourteenExclusion
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightOpeningSources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortySixFiftyComplete

/-! The SAME complete C11/head17 history and original K7 guards exclude
the actual zero Q47.drop3 reverse outlet. All earlier records, full
phase46/48/50 maps, and literal terminal suffixes are retained.
This does not exclude the complementary positive outlet.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightOpeningSources PhaseFortySixFiftyComplete
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseFiftyThreeSeventeenHeadSeventeenCollar
open PhaseFiftyThreeSeventeenElevenEarlierResiduals
open PhaseFiftyThreeSeventeenElevenFollowingSix
open PhaseFortyEightZeroTwelveTenFourteenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFiftyThreeSeventeenElevenZeroFollowingExclusion

private theorem three_residual_cut (D : List Nat) (hD : bounded D) :
    sevenPhase48Residual (3::D) 14=
      8::paddedScan D 0 0 (3+exitCarry D.reverse 0) 2 := by
  have hDr : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hq : (3+exitCarry D.reverse 0)/10=0 := by omega
  have hm : (3+exitCarry D.reverse 0)%10=3+exitCarry D.reverse 0 :=
    Nat.mod_eq_of_lt (by omega)
  unfold sevenPhase48Residual paddedScan
  rw [ffba_seven_eight_reverse_digits_cons 3 D 0]
  simp only [digits,exitCarry,List.reverse_cons,exit_append,hq,hm,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,List.cons_append,
    List.zipWith_cons_cons]

private theorem six_balance (c : Nat) : 6+c+1=7+c := by omega

structure SeventeenElevenOriginalPositiveFollowingData
    (Q : Nat → List Nat) (C D E F K R A B X S : List Nat) : Prop where
  earlier : SeventeenElevenFollowingSixData Q C D E F K R A B X S
  opening : SevenEvenOpeningTrace Q
  opening_facts : SevenEightOpeningFacts Q
  phase46_50 : FortySixFiftyTrace Q
  following47_reverse : exitCarry ((Q 47).drop 3).reverse 1=1

/-- Original K7 guards feed the accepted opening producer directly.
The complete C11 carrier and all three accepted records are preserved. -/
theorem phase53_eleven_original_k7_positive_following
    (Q : Nat → List Nat) (C D E F K R A B X S : List Nat)
    (hReturn : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h : SeventeenElevenFollowingSixData Q C D E F K R A B X S) :
    SeventeenElevenOriginalPositiveFollowingData Q C D E F K R A B X S := by
  have hEight : (Q 49).tail.headD 0=8 := by
    simp only [h.earlier.word49,List.tail_cons,List.headD_cons]
  have hKeep := returning_phase43_seven_eight_opening_five Q hReturn hsix hp hk7 hEight
  have hEven := hKeep.2.2.1
  have hOpening := hKeep.2.2.2
  have hEvenKeep := hEven
  have hOpeningKeep := hOpening
  obtain ⟨w,q,n,r,y,e,z,P45,A46,K47,G48,R49,h45,h46word,h47word,h48word,h49word,
    hP,hA,hK,hG,hR,hPne,hAne,hKne,hGne,hRne,hq,hr,he,
    hqb,hrb,heb,hPf,hKf,hRf,hAword,hGword,hMap46,hMap48,
    hAP,hKP,hGK,hRK,hRows⟩ := hEven
  obtain ⟨h45Five,h43Heads,h44Nine,h44Reverse,h45Following,
    h46Eleven,h47Eleven,h47Reverse,h48Three,h48Reverse,h49Reverse⟩ := hOpening
  have hn : n=11 := by
    simpa only [h47word,List.tail_cons,List.headD_cons] using h47Eleven
  have hy : y=3 := by
    simpa only [h48word,List.tail_cons,List.headD_cons] using h48Three
  have hz : z=8 := by
    simpa only [h49word,List.tail_cons,List.headD_cons] using hEight
  have hKr : exitCarry K47.reverse 1=0 := by
    simpa only [h47word,List.tail_cons] using h47Reverse
  have hDropK : (Q 47).drop 3=K47.tail := by
    rw [h47word] <;> cases K47 <;> rfl
  have hKTail : bounded K47.tail := fun x hx => hK x (List.mem_of_mem_tail hx)
  have hKBit : exitCarry K47.tail.reverse 1≤1 :=
    exit_bound K47.tail.reverse 1 (by decide)
      (fun x hx => hKTail x (List.mem_reverse.mp hx))
  have hDropBit : exitCarry ((Q 47).drop 3).reverse 1≤1 := by
    simpa only [hDropK] using hKBit
  have h49same : Q 49=7::8::R49 := by simpa only [hz] using h49word
  have hRword : R49=12::S :=
    (List.cons.inj (List.cons.inj (h49same.symm.trans h.earlier.word49)).2).2
  have hMap0 : sevenPhase48Residual (3::G48) 14=(8::12::S)++[4] := by
    simpa only [hy,hz,hRword] using hMap48
  have hMap : paddedScan G48 0 0 (3+exitCarry G48.reverse 0) 2=
      (12::S)++[4] := by
    have hc := hMap0
    rw [three_residual_cut G48 hG] at hc
    exact (List.cons.inj (by simpa only [List.cons_append] using hc)).2
  have hHistory : FortySixFiftyTrace Q :=
    (returning_phase46_fifty_complete Q hReturn).2.2.2.2
  have hHistoryKeep := hHistory
  obtain ⟨hEdges,L45,h45L,hL,hLNe,hLr,h45r,h46L,
    h46b,h47b,h48b,h49b,h50b,h46map,h47f,h47r,h48Aligned,h48map,
    h49f,h49r,h50Aligned,h50map⟩ := hHistory
  have hFull46 : paddedScan (Q 46) 1 1
      (6+exitCarry (Q 46).reverse 1) 4=Q 47++[10] := h46map
  have hState47 : Terminal16State (Q 47++[10,13]) 7 := by
    have hs := padded_terminal16_state (Q 46) (Q 47++[10])
      1 1 (6+exitCarry (Q 46).reverse 1) 4 7 h46b
      (by decide) (by decide) (by decide)
      (six_balance (exitCarry (Q 46).reverse 1)) hFull46.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,List.nil_append] using hs
  have h47same : Q 47=16::11::K47 := by simpa only [hn] using h47word
  have hState0 : Terminal16State (16::11::(K47++[10,13])) 7 := by
    simpa only [h47same,List.cons_append] using hState47
  have hState1 : Terminal16State (11::(K47++[10,13])) 9 :=
    terminal16_normal_step (11::(K47++[10,13])) 7 16 hState0 (by decide) (by decide)
  have hStateK : Terminal16State (K47++[10,13]) 2 :=
    terminal16_normal_step (K47++[10,13]) 9 11 hState1 (by decide) (by decide)
  have hXhead : 4≤X.tail.headD 0 := by
    rcases h.following_cells with h4|h8|h9
    · rw [h4.1] <;> decide
    · rw [h8.1] <;> decide
    · rw [h9.1] <;> decide
  have hPositive : exitCarry ((Q 47).drop 3).reverse 1=1 := by
    by_cases hZero : exitCarry ((Q 47).drop 3).reverse 1=0
    · have hKFollowing : exitCarry K47.tail.reverse 1=0 :=
        (congrArg (fun W : List Nat => exitCarry W.reverse 1) hDropK).symm.trans hZero
      rcases h.earlier.rows50 with hTen|hFourteen
      · have hMapTen : paddedScan G48 0 0 (3+exitCarry G48.reverse 0) 2=
            (12::10::S.tail)++[4] := by
          have hh := hMap
          rw [hTen.1] at hh
          exact hh
        have hBad : (10:Nat)=14 :=
          (phase48_zero_twelve_ten_fourteen_preimage K47 G48 S.tail 10 hK hG hKne
            hKr hKFollowing hGword hStateK (Or.inl rfl) hMapTen).1
        exact False.elim (by omega)
      · have hMapFourteen : paddedScan G48 0 0 (3+exitCarry G48.reverse 0) 2=
            (12::14::S.tail)++[4] := by
          have hh := hMap
          rw [hFourteen.1] at hh
          exact hh
        exact False.elim (phase48_phase50_zero_twelve_fourteen_impossible
          K47 G48 S.tail X.tail hK hG hKne hKr hKFollowing hGword hStateK
          hMapFourteen h.earlier.bounded49_following h.earlier.image50_following_bounded
          hFourteen.2.1 hFourteen.2.2.1 hFourteen.2.2.2 hXhead)
    · omega
  exact ⟨h,hEvenKeep,hOpeningKeep,hHistoryKeep,hPositive⟩

/-- This attachment keeps the original HeadSeventeenData intact.
No additional Q49 word, source head, or independent port is assumed. -/
theorem phase53_head17_eleven_original_k7_positive_following
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (hReturn : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h : SeventeenHeadSeventeenData Q C D E F K R A B)
    (hEleven : C.headD 0=11) :
    ∃ X S : List Nat, SeventeenElevenOriginalPositiveFollowingData Q C D E F K R A B X S := by
  obtain ⟨X,S,hFull⟩ := phase53_head17_eleven_following_six Q C D E F K R A B h hEleven
  exact ⟨X,S,phase53_eleven_original_k7_positive_following
    Q C D E F K R A B X S hReturn hsix hp hk7 hFull⟩

#print axioms phase53_eleven_original_k7_positive_following
#print axioms phase53_head17_eleven_original_k7_positive_following
end PhaseFiftyThreeSeventeenElevenZeroFollowingExclusion
end UniformCapLeftTailDynamics
