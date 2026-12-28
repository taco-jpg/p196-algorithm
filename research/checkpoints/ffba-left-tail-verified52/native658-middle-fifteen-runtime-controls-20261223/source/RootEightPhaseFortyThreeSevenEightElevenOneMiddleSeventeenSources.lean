import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleRemaining
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineSeventeen

/-! Necessary same-word fifth-column preimages for the actual middle o17 arm.
The complete phase46 and phase48 residuals retain their original pads and ports.
Source only: compilation and kernel verification remain pending. -/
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


namespace PhaseFortyThreeSevenEightElevenOneMiddleSeventeenSources

open PhaseFortyThreeSevenEightElevenOneMiddleActual
open PhaseFortyThreeSevenEightElevenOneMiddleTenEleven
open PhaseFortyThreeSevenEightElevenOneMiddleRemaining
open PhaseFortyThreeSevenEightElevenOneNineSeventeen

def MiddleSeventeenFifthRows (t s c b l q : Nat) : Prop :=
  (t=11 ∧ s=9 ∧ c=1 ∧ b=0 ∧ l=6 ∧ q=0) ∨
  (t=11 ∧ s=14 ∧ c=0 ∧ b=9 ∧ l=6 ∧ q=0) ∨
  (t=14 ∧ s=10 ∧ c=0 ∧ b=1 ∧ l=7 ∧ q=1) ∨
  (t=14 ∧ s=14 ∧ c=1 ∧ b=10 ∧ l=7 ∧ q=1) ∨
  (t=15 ∧ s=10 ∧ c=1 ∧ b=2 ∧ l=8 ∧ q=0) ∨
  (t=15 ∧ s=15 ∧ c=0 ∧ b=11 ∧ l=8 ∧ q=0)

private theorem middle_seventeen_selected (t o u a k r d : Nat)
    (h : MiddlePhase46SourceRows t o u a k r d) (ho : o=17) :
    u=1 ∧ a=15 ∧ k=8 ∧ r=0 ∧ d=17 := by
  rcases h with h10 | h13 | h17
  · exact False.elim ((by decide : (17:Nat)≠10) (ho.symm.trans h10.2.1))
  · exact False.elim ((by decide : (17:Nat)≠13) (ho.symm.trans h13.1))
  · exact h17.2

theorem fifteen_residual_head_lower (B L : List Nat)
    (hB : bounded B) (hL : bounded L)
    (hmap : L=phase52FifteenResidual B) : 5≤L.headD 0 := by
  by_cases hUpper : L.headD 0≤5
  · have heq := (phase46_fifteen_tail_five_port B L hB hL hmap hUpper).2.1
    simpa only [heq] using (Nat.le_refl 5)
  · exact Nat.le_of_lt (Nat.lt_of_not_ge hUpper)

private theorem middle_seventeen_head_not_eleven (t l q u e : Nat)
    (h : MiddleSeventeenSourceRows t l q u e) : l≠11 := by
  rcases h with h11 | h14 | h15
  · intro hl
    exact (by decide : (11:Nat)≠6) (hl.symm.trans h11.2.1)
  · intro hl
    exact (by decide : (11:Nat)≠7) (hl.symm.trans h14.2.1)
  · intro hl
    exact (by decide : (11:Nat)≠8) (hl.symm.trans h15.2.1)

private theorem middle_seventeen_fifth_scalar
    (t s c b r l q u e : Nat)
    (hs : s≤18) (hc : c≤1) (hb : b≤18) (hr : r≤1)
    (hsr : (s+c)/10=1)
    (hB : b=(s+1)%10+(s+c)%10)
    (hL : l=(b+1)%10+5+(b+r)/10)
    (hRows : MiddleSeventeenSourceRows t l q u e) :
    MiddleSeventeenFifthRows t s c b l q := by
  have hcCases : c=0 ∨ c=1 := by
    clear hs hb hr hsr hB hL hRows
    omega
  have hrCases : r=0 ∨ r=1 := by
    clear hs hc hb hsr hB hL hRows hcCases
    omega
  have hsCases : s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨
      s=14 ∨ s=15 ∨ s=16 ∨ s=17 ∨ s=18 := by
    clear hB hL hRows hb hr hcCases hrCases
    omega
  rcases hsCases with rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;>
    rcases hcCases with rfl | rfl <;>
    rcases hrCases with rfl | rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hB hsr <;>
    subst b <;>
    simp only [Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] at hL
  all_goals
    rcases hRows with h11 | h14 | h15
    · rcases h11 with ⟨rfl,rfl,rfl,hu,he⟩
      unfold MiddleSeventeenFifthRows
      omega
    · rcases h14 with ⟨rfl,rfl,rfl,hu,he⟩
      unfold MiddleSeventeenFifthRows
      omega
    · rcases h15 with ⟨rfl,rfl,rfl,hu,he⟩
      unfold MiddleSeventeenFifthRows
      omega

theorem middle_seventeen_complete_fifth_sources
    (S B L U T : List Nat) (t : Nat)
    (hS : bounded S) (hB : bounded B) (hL : bounded L) (hU : bounded U)
    (hLne : L≠[]) (hUne : U≠[])
    (hSr : exitCarry S.reverse 1=1) (hBword : B=aligned S 1 1)
    (h46 : L=phase52FifteenResidual B)
    (hUword : U=aligned L 0 1) (hLr : exitCarry L.reverse 1=0)
    (h48 : eightElevenPhase48Tail 17 U=(t::T)++[4])
    (ht : t=11 ∨ t=14 ∨ t=15) :
    S≠[] ∧ B≠[] ∧
      MiddleSeventeenFifthRows t (S.headD 0) (exitCarry S.tail.reverse 1)
        (B.headD 0) (L.headD 0) (exitCarry L.tail.reverse 1) := by
  have hRows := middle_seventeen_complete_source_rows L U T t
    hL hU hLne hUne (fifteen_residual_head_lower B L hB hL h46) hUword hLr h48 ht
  have hBne : B≠[] := by
    intro hn
    have hLword : L=[11] := by
      simpa only [hn,phase52FifteenResidual,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd] using h46
    have hHead : L.headD 0=11 := by simp only [hLword,List.headD_cons]
    exact middle_seventeen_head_not_eleven t (L.headD 0)
      (exitCarry L.tail.reverse 1) (U.headD 0) (exitCarry U.reverse 0) hRows hHead
  have hSne : S≠[] := by
    intro hn
    apply hBne
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hBword
  have hs : S.headD 0≤18 := by
    cases S with
    | nil => exact (by decide : (0:Nat)≤18)
    | cons s C => exact hS s (by simp)
  have hb : B.headD 0≤18 := by
    cases B with
    | nil => exact (by decide : (0:Nat)≤18)
    | cons b C => exact hB b (by simp)
  have hc := ffba_seven_even_tail_bound S 1 hS (by decide)
  have hr := ffba_seven_even_tail_bound B 1 hB (by decide)
  have hSqu : (S.headD 0+exitCarry S.tail.reverse 1)/10=1 :=
    (ffba_seven_even_reverse_head S 1 hSne).symm.trans hSr
  have hBhead := ffba_seven_even_aligned_head S B 1 1 hSne hBword
  have hLhead : L.headD 0=(B.headD 0+1)%10+5+
      (B.headD 0+exitCarry B.tail.reverse 1)/10 := by
    obtain ⟨b,C,hBC⟩ := List.exists_cons_of_ne_nil hBne
    have hh := congrArg (fun X : List Nat => X.headD 0) h46
    simpa only [hBC,phase52FifteenResidual,digits,List.cons_append,
      List.zipWith_cons_cons,List.headD_cons,List.tail_cons,List.reverse_cons,
      exit_append,exitCarry,Nat.add_assoc] using hh
  exact ⟨hSne,hBne,middle_seventeen_fifth_scalar t (S.headD 0)
    (exitCarry S.tail.reverse 1) (B.headD 0) (exitCarry B.tail.reverse 1)
    (L.headD 0) (exitCarry L.tail.reverse 1) (U.headD 0) (exitCarry U.reverse 0)
    hs hc hb hr hSqu hBhead hLhead hRows⟩

abbrev MiddleSeventeenActualFifthRows (Q : Nat → List Nat) : Prop :=
  MiddleSeventeenFifthRows ((Q 49).tail.tail.tail.headD 0)
    ((Q 45).tail.tail.tail.tail.headD 0)
    (exitCarry (Q 45).tail.tail.tail.tail.tail.reverse 1)
    ((Q 46).tail.tail.tail.headD 0)
    ((Q 47).tail.tail.tail.headD 0)
    (exitCarry (Q 47).tail.tail.tail.tail.reverse 1)

theorem eleven_one_middle_seventeen_actual_fifth_sources
    (Q : Nat → List Nat) (hMiddle : ElevenOneMiddleActualTrace Q)
    (ho : (Q 45).tail.tail.tail.headD 0=17) :
    MiddleSeventeenActualFifthRows Q := by
  have hEarlier : ElevenOneEarlierSources Q := hMiddle.2.1.1
  have hOne : SevenEightElevenOneFollowingTrace Q := hEarlier.1
  have hEven : SevenEvenOpeningTrace Q := hEarlier.2.1
  have hEight : SevenEightOpeningFacts Q := hEarlier.2.2.1
  have hPhase48 : SevenEightElevenPhase48Trace Q := hEarlier.2.2.2
  have hActual : MiddlePhase46ActualRows Q := hMiddle.2.2.2.1
  have hSelected := middle_seventeen_selected ((Q 49).tail.tail.tail.headD 0)
    ((Q 45).tail.tail.tail.headD 0)
    (exitCarry (Q 45).tail.tail.tail.tail.reverse 1)
    ((Q 46).tail.tail.headD 0) ((Q 47).tail.tail.headD 0)
    (exitCarry (Q 47).tail.tail.tail.reverse 1)
    ((Q 48).tail.tail.headD 0) hActual ho
  obtain ⟨t,b,T49,T,B50,D50,A50,G,V53,
    h49one,h50,h51,h52,h53,hTshape,_⟩ := hOne
  have ht : t=11 ∨ t=14 ∨ t=15 := by
    simpa only [MiddleTargets,h49one,hTshape,List.tail_cons,List.headD_cons] using hMiddle.2.2.1
  obtain ⟨w,q,n,r,y,e,h,O,A,K,D,R,
    h45,h46,h47,h48,h49,hO,hA,hK,hD,hR,hOne,hAne,hKne,hDne,hRne,
    hqdef,hrdef,hedef,hqb,hrb,heb,hOf,hKf,hRf,hAword,hDword,
    hMap46,hMap48,hAO,hKO,hDK,hRK,hrows⟩ := hEven
  obtain ⟨hw5,hLset,hM9,hMr0,hPr1,hn46,hn47,hKr0,hy3,hYr0,hRr⟩ := hEight
  have hn : n=11 := by simpa only [h47,List.tail_cons,List.headD_cons] using hn47
  have hy : y=3 := by simpa only [h48,List.tail_cons,List.headD_cons] using hy3
  have hAactual : (Q 46).tail.tail.headD 0=A.headD 0 := by
    obtain ⟨a,B,hAB⟩ := List.exists_cons_of_ne_nil hAne
    simp only [h46,hAB,List.cons_append,List.tail_cons,List.headD_cons]
  have hAhead : A.headD 0=15 := hAactual.symm.trans hSelected.2.1
  have hKhead : K.headD 0=8 := by
    simpa only [h47,List.tail_cons] using hSelected.2.2.1
  have hKtail : exitCarry K.tail.reverse 1=0 := by
    simpa only [h47,List.tail_cons] using hSelected.2.2.2.1
  have hDhead : D.headD 0=17 := by
    simpa only [h48,List.tail_cons] using hSelected.2.2.2.2
  obtain ⟨o,S,hOcons⟩ := List.exists_cons_of_ne_nil hOne
  have ho17 : o=17 := by
    simpa only [h45,hOcons,List.tail_cons,List.headD_cons] using ho
  have hOshape : O=17::S := by simpa only [ho17] using hOcons
  have hSr : exitCarry S.reverse 1=1 := by
    simpa only [h45,hOshape,List.tail_cons] using hSelected.1
  have hS : bounded S := by
    intro x hx
    apply hO x
    rw [hOshape]
    exact List.mem_cons_of_mem 17 hx
  obtain ⟨a,B,hAcons⟩ := List.exists_cons_of_ne_nil hAne
  have ha15 : a=15 := by simpa only [hAcons,List.headD_cons] using hAhead
  have hAshape : A=15::B := by simpa only [ha15] using hAcons
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem 15 hx
  obtain ⟨k,L,hKcons⟩ := List.exists_cons_of_ne_nil hKne
  have hk8 : k=8 := by simpa only [hKcons,List.headD_cons] using hKhead
  have hKshape : K=8::L := by simpa only [hk8] using hKcons
  have hL : bounded L := by
    intro x hx
    apply hK x
    rw [hKshape]
    exact List.mem_cons_of_mem 8 hx
  have hLr : exitCarry L.reverse 1=0 := by
    simpa only [hKshape,List.tail_cons] using hKtail
  obtain ⟨d,U,h48new,hU,hUne,hULen,hd,hCut48⟩ := hPhase48
  have hDshape : D=d::U := by
    have hh : 14::3::D=14::3::d::U := by
      simpa only [hy] using h48.symm.trans h48new
    exact (List.cons.inj (List.cons.inj hh).2).2
  have hd17 : d=17 := by simpa only [hDshape,List.headD_cons] using hDhead
  have hDfull : D=17::U := by simpa only [hd17] using hDshape
  have hUword : U=aligned L 0 1 := by
    have hh : D=aligned (8::L) 1 1 := by simpa only [hKshape] using hDword
    have hs := hh.trans (aligned_cons 8 L 1 1)
    have hDcut : D=17::aligned L 0 1 := by
      simpa only [hLr,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hs
    exact (List.cons.inj (hDfull.symm.trans hDcut)).2
  have hLne : L≠[] := by
    intro hn
    apply hUne
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hUword
  have h48eleven : eightElevenPhase48Tail 17 U=(t::T)++[4] := by
    simpa only [hd17,h49one,hTshape,List.tail_cons] using hCut48
  have h46actual : 11::K=sevenPhase46Residual (11::A) 1 0 := by
    simpa only [hn] using hMap46
  have hKmap : K=elevenPhase46Tail A :=
    (List.cons.inj (h46actual.trans (phase46_eleven_complete_factor A hA))).2
  have hLmap : L=phase52FifteenResidual B := by
    have hh : 8::L=elevenPhase46Tail (15::B) := by
      simpa only [hKshape,hAshape] using hKmap
    rw [phase46_fifteen_complete_factor B hB] at hh
    exact (List.cons.inj hh).2
  have hBaligned : B=aligned S 1 1 := by
    have hh : 15::B=15::aligned S 1 1 := by
      simpa only [hAshape,hOshape,aligned_cons,hSr,
        Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hAword
    exact (List.cons.inj hh).2
  have hCut := middle_seventeen_complete_fifth_sources S B L U T t
    hS hB hL hU hLne hUne hSr hBaligned hLmap hUword hLr h48eleven ht
  have hActualB : (Q 46).tail.tail.tail.headD 0=B.headD 0 := by
    obtain ⟨b,C,hBC⟩ := List.exists_cons_of_ne_nil hCut.2.1
    simp only [h46,hAshape,hBC,List.cons_append,List.tail_cons,List.headD_cons]
  simpa only [MiddleSeventeenActualFifthRows,h49one,hTshape,h45,hOshape,
    hActualB,h47,hKshape,List.tail_cons,List.headD_cons] using hCut.2.2

theorem eleven_one_middle_seventeen_sources
    (Q : Nat → List Nat) (hMiddle : ElevenOneMiddleActualTrace Q) :
    ElevenOneMiddleRemainingTrace Q ∧
      ((Q 45).tail.tail.tail.headD 0=17 → MiddleSeventeenActualFifthRows Q) := by
  exact ⟨eleven_one_middle_remaining_sources Q hMiddle,
    fun ho => eleven_one_middle_seventeen_actual_fifth_sources Q hMiddle ho⟩

theorem returning_phase43_seven_eight_eleven_one_middle_seventeen_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((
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
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=17 →
      MiddleSeventeenActualFifthRows Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_middle_remaining Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho
  have hMiddle := hKeep.2 h11 hone hTargets
  exact eleven_one_middle_seventeen_actual_fifth_sources Q hMiddle.1.1 ho

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_seventeen_sources
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  ((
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
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      MiddleTargets Q → (Q 45).tail.tail.tail.headD 0=17 →
      MiddleSeventeenActualFifthRows Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_middle_remaining Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets ho
  have hMiddle := hKeep.2 h11 hone hTargets
  exact eleven_one_middle_seventeen_actual_fifth_sources Q hMiddle.1.1 ho

end PhaseFortyThreeSevenEightElevenOneMiddleSeventeenSources
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenSources.fifteen_residual_head_lower
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenSources.middle_seventeen_complete_fifth_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenSources.eleven_one_middle_seventeen_actual_fifth_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenSources.eleven_one_middle_seventeen_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenSources.returning_phase43_seven_eight_eleven_one_middle_seventeen_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleSeventeenSources.returning_phase12_two_second9_seven_eight_eleven_one_middle_seventeen_sources
