import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleTenExclusion

/-! A same-word obstruction for the actual middle o13/t11 alternative.
The d17 map keeps its true low inlet1, reflected inlet0 and terminal4.
Both entire previous physical producers remain literal first conjuncts.
This source has not been compiled or kernel checked. -/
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

namespace PhaseFortyThreeSevenEightElevenOneMiddleRemaining

open PhaseFortyThreeSevenEightElevenOneMiddleActual
open PhaseFortyThreeSevenEightElevenOneMiddleTenEleven
open PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion

/-- These are correlated fields of the same phase48 source and target. -/
def MiddleSeventeenSourceRows (t l q u e : Nat) : Prop :=
  (t=11 ∧ l=6 ∧ q=0 ∧ u=12 ∧ e=1) ∨
  (t=14 ∧ l=7 ∧ q=1 ∧ u=15 ∧ e=1) ∨
  (t=15 ∧ l=8 ∧ q=0 ∧ u=16 ∧ e=1)

private theorem middle_thirteen_row
    (t o u a k r d : Nat)
    (h : MiddlePhase46SourceRows t o u a k r d) (ho : o=13) :
    u=0 ∧ a=6 ∧ k=8 ∧ r=0 ∧ d=17 := by
  rcases h with h10 | h13 | h17
  · exact False.elim ((by decide : (13:Nat)≠10) (ho.symm.trans h10.2.1))
  · exact h13.2
  · exact False.elim ((by decide : (13:Nat)≠17) (ho.symm.trans h17.1))

/-- All arithmetic is isolated from the actual list contexts. -/
private theorem middle_seventeen_scalar
    (l q u c t : Nat) (hl : 5≤l) (hq : q≤1) (hc : c≤1)
    (hquot : (l+q)/10=0) (hu : u=l%10+(l+q)%10)
    (htarget : (u+1)%10+(17+(u+c)/10)%10=t)
    (ht : t=11 ∨ t=14 ∨ t=15) :
    MiddleSeventeenSourceRows t l q u ((u+c)/10) := by
  have hsmall : l+q<10 := by omega
  have hsum : u=2*l+q := by omega
  have hulo : 10≤u := by omega
  have huhi : u≤18 := by omega
  have he : (u+c)/10=1 := by omega
  have hnext : t=u-1 := by omega
  rcases ht with h11 | h14 | h15
  · exact Or.inl ⟨h11,by omega,by omega,by omega,he⟩
  · exact Or.inr (Or.inl ⟨h14,by omega,by omega,by omega,he⟩)
  · exact Or.inr (Or.inr ⟨h15,by omega,by omega,by omega,he⟩)

private theorem six_head_six_scalar (b c : Nat)
    (h : b%10+6+(b+c)/10=6) : b=0 := by
  omega

private theorem one_one_zero_quotient_head (s c : Nat)
    (hquot : (s+c)/10=0) :
    (s+1)%10+(s+c)%10≠0 := by
  omega

/-- The actual d17 cut has low inlet1 and reflected inlet0. The complete
terminal4 equation is consumed before selecting any head or carry row. -/
theorem middle_seventeen_complete_source_rows
    (L U T : List Nat) (t : Nat)
    (hL : bounded L) (hU : bounded U)
    (hLne : L≠[]) (hUne : U≠[]) (hlower : 5≤L.headD 0)
    (hUword : U=aligned L 0 1) (hLr : exitCarry L.reverse 1=0)
    (hmap : eightElevenPhase48Tail 17 U=(t::T)++[4])
    (ht : t=11 ∨ t=14 ∨ t=15) :
    MiddleSeventeenSourceRows t (L.headD 0)
      (exitCarry L.tail.reverse 1) (U.headD 0) (exitCarry U.reverse 0) := by
  have hq := ffba_seven_even_tail_bound L 1 hL (by decide)
  have hc := ffba_seven_even_tail_bound U 0 hU (by decide)
  have hLquot : (L.headD 0+exitCarry L.tail.reverse 1)/10=0 :=
    (ffba_seven_even_reverse_head L 1 hLne).symm.trans hLr
  have hAligned : U.headD 0=
      L.headD 0%10+(L.headD 0+exitCarry L.tail.reverse 1)%10 := by
    simpa only [Nat.add_zero] using
      ffba_seven_even_aligned_head L U 0 1 hLne hUword
  have hUr := ffba_seven_even_reverse_head U 0 hUne
  have hFirst := ffba_seven_even_padded_head U (t::T) 1 0
    ((17+exitCarry U.reverse 0)%10) (2+exitCarry U 1) 4
    hUne (by intro hn; cases hn) hmap
  have hTarget : (U.headD 0+1)%10+
      (17+(U.headD 0+exitCarry U.tail.reverse 0)/10)%10=t := by
    simpa only [List.headD_cons,hUr] using hFirst
  have hRow := middle_seventeen_scalar (L.headD 0)
    (exitCarry L.tail.reverse 1) (U.headD 0) (exitCarry U.tail.reverse 0) t
    hlower hq hc hLquot hAligned hTarget ht
  simpa only [hUr] using hRow

/-- The empty source gives [11]. For a nonempty source, equality at6
forces its actual first coefficient0; no independent head is chosen. -/
theorem six_phase46_head_six_zero
    (B L : List Nat) (hmap : L=sixPhase46Tail B)
    (hhead : L.headD 0=6) : B.headD 0=0 := by
  cases B with
  | nil =>
    have hL : L=[11] := by
      simpa only [sixPhase46Tail,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd] using hmap
    have hbad : (11:Nat)=6 := by simpa only [hL,List.headD_cons] using hhead
    exact False.elim ((by decide : (11:Nat)≠6) hbad)
  | cons b C =>
    have hFirst : L.headD 0=b%10+6+exitCarry (b::C).reverse 1 := by
      have hh := congrArg (fun X : List Nat => X.headD 0) hmap
      simpa only [sixPhase46Tail,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
    have hRev : exitCarry (b::C).reverse 1=(b+exitCarry C.reverse 1)/10 := by
      simp only [List.reverse_cons,exit_append,exitCarry]
    have hScalar : b%10+6+(b+exitCarry C.reverse 1)/10=6 := by
      simpa only [hRev] using hFirst.symm.trans hhead
    simpa only [List.headD_cons] using six_head_six_scalar b (exitCarry C.reverse 1) hScalar

/-- A reverse-one outlet0 makes the source nonempty. Its real low inlet1
then prevents the aligned first coefficient from vanishing. -/
theorem aligned_one_one_reverse_zero_head_ne_zero
    (S B : List Nat) (hSr : exitCarry S.reverse 1=0)
    (hBword : B=aligned S 1 1) : B.headD 0≠0 := by
  cases S with
  | nil =>
    have hbad : (1:Nat)=0 := by
      simpa only [List.reverse_nil,exitCarry] using hSr
    exact False.elim ((by decide : (1:Nat)≠0) hbad)
  | cons s P =>
    have hQuot : (s+exitCarry P.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hSr
    have hHead : B.headD 0=(s+1)%10+(s+exitCarry P.reverse 1)%10 := by
      simpa only [aligned_cons,List.headD_cons] using
        congrArg (fun X : List Nat => X.headD 0) hBword
    intro hZero
    exact one_one_zero_quotient_head s (exitCarry P.reverse 1) hQuot
      (hHead.symm.trans hZero)

/-- The phase46 and phase48 cuts refer to the same L, and the phase46
source B is the actual alignment of S with both inlets1. -/
theorem phase46_six_phase48_eleven_impossible
    (S B L U T : List Nat)
    (hL : bounded L) (hU : bounded U)
    (hLne : L≠[]) (hUne : U≠[])
    (hSr : exitCarry S.reverse 1=0) (hBword : B=aligned S 1 1)
    (h46 : L=sixPhase46Tail B)
    (hUword : U=aligned L 0 1) (hLr : exitCarry L.reverse 1=0)
    (h48 : eightElevenPhase48Tail 17 U=(11::T)++[4]) : False := by
  have hLower : 5≤L.headD 0 :=
    Nat.le_trans (by decide : (5:Nat)≤6) (six_phase46_tail_head_lower B L h46)
  have hRows := middle_seventeen_complete_source_rows L U T 11
    hL hU hLne hUne hLower hUword hLr h48 (Or.inl rfl)
  have hLhead : L.headD 0=6 := by
    rcases hRows with h11 | h14 | h15
    · exact h11.2.1
    · exact False.elim ((by decide : (11:Nat)≠14) h14.1)
    · exact False.elim ((by decide : (11:Nat)≠15) h15.1)
  exact aligned_one_one_reverse_zero_head_ne_zero S B hSr hBword
    (six_phase46_head_six_zero B L h46 hLhead)

/-- Pull the raw obstruction back through the complete actual phase46
and phase48 words. All original physical hypotheses remain in hMiddle. -/
theorem eleven_one_middle_thirteen_eleven_impossible
    (Q : Nat → List Nat) (hMiddle : ElevenOneMiddleActualTrace Q)
    (ho : (Q 45).tail.tail.tail.headD 0=13)
    (htarget : (Q 49).tail.tail.tail.headD 0=11) : False := by
  have hEarlier : ElevenOneEarlierSources Q := hMiddle.2.1.1
  have hOne : SevenEightElevenOneFollowingTrace Q := hEarlier.1
  have hEven : SevenEvenOpeningTrace Q := hEarlier.2.1
  have hEight : SevenEightOpeningFacts Q := hEarlier.2.2.1
  have hPhase48 : SevenEightElevenPhase48Trace Q := hEarlier.2.2.2
  have hActual : MiddlePhase46ActualRows Q := hMiddle.2.2.2.1
  have hSelected := middle_thirteen_row ((Q 49).tail.tail.tail.headD 0)
    ((Q 45).tail.tail.tail.headD 0)
    (exitCarry (Q 45).tail.tail.tail.tail.reverse 1)
    ((Q 46).tail.tail.headD 0) ((Q 47).tail.tail.headD 0)
    (exitCarry (Q 47).tail.tail.tail.reverse 1)
    ((Q 48).tail.tail.headD 0) hActual ho
  obtain ⟨t,b,T49,T,B50,D50,A50,G,V53,
    h49one,h50,h51,h52,h53,hTshape,_⟩ := hOne
  have ht : t=11 := by
    simpa only [h49one,hTshape,List.tail_cons,List.headD_cons] using htarget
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
  have hAhead : A.headD 0=6 := hAactual.symm.trans hSelected.2.1
  have hKhead : K.headD 0=8 := by
    simpa only [h47,List.tail_cons] using hSelected.2.2.1
  have hKtail : exitCarry K.tail.reverse 1=0 := by
    simpa only [h47,List.tail_cons] using hSelected.2.2.2.1
  have hDhead : D.headD 0=17 := by
    simpa only [h48,List.tail_cons] using hSelected.2.2.2.2
  obtain ⟨o,S,hOcons⟩ := List.exists_cons_of_ne_nil hOne
  have ho13 : o=13 := by
    simpa only [h45,hOcons,List.tail_cons,List.headD_cons] using ho
  have hOshape : O=13::S := by simpa only [ho13] using hOcons
  have hSr : exitCarry S.reverse 1=0 := by
    simpa only [h45,hOshape,List.tail_cons] using hSelected.1
  obtain ⟨a,B,hAcons⟩ := List.exists_cons_of_ne_nil hAne
  have ha6 : a=6 := by simpa only [hAcons,List.headD_cons] using hAhead
  have hAshape : A=6::B := by simpa only [ha6] using hAcons
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem 6 hx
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
  have h48eleven : eightElevenPhase48Tail 17 U=(11::T)++[4] := by
    simpa only [hd17,h49one,hTshape,ht,List.tail_cons] using hCut48
  have h46actual : 11::K=sevenPhase46Residual (11::A) 1 0 := by
    simpa only [hn] using hMap46
  have hKmap : K=elevenPhase46Tail A :=
    (List.cons.inj (h46actual.trans (phase46_eleven_complete_factor A hA))).2
  have hLmap : L=sixPhase46Tail B := by
    have hh : 8::L=elevenPhase46Tail (6::B) := by
      simpa only [hKshape,hAshape] using hKmap
    rw [phase46_six_complete_factor B hB] at hh
    exact (List.cons.inj hh).2
  have hBaligned : B=aligned S 1 1 := by
    have hh : 6::B=6::aligned S 1 1 := by
      simpa only [hAshape,hOshape,aligned_cons,hSr,
        Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hAword
    exact (List.cons.inj hh).2
  exact phase46_six_phase48_eleven_impossible S B L U T
    hL hU hLne hUne hSr hBaligned hLmap hUword hLr h48eleven

/-- All seven old scalar coordinates remain attached. Target11 has only
the o17 alternative; the o13 alternative retains target14 or target15. -/
def MiddleRemainingSourceRows (t o u a k r d : Nat) : Prop :=
  ((t=14 ∨ t=15) ∧ o=13 ∧ u=0 ∧ a=6 ∧ k=8 ∧ r=0 ∧ d=17) ∨
  ((t=11 ∨ t=14 ∨ t=15) ∧ o=17 ∧ u=1 ∧ a=15 ∧ k=8 ∧ r=0 ∧ d=17)

abbrev MiddleRemainingActualRows (Q : Nat → List Nat) : Prop :=
  MiddleRemainingSourceRows ((Q 49).tail.tail.tail.headD 0)
    ((Q 45).tail.tail.tail.headD 0)
    (exitCarry (Q 45).tail.tail.tail.tail.reverse 1)
    ((Q 46).tail.tail.headD 0) ((Q 47).tail.tail.headD 0)
    (exitCarry (Q 47).tail.tail.tail.reverse 1) ((Q 48).tail.tail.headD 0)

private theorem middle_remaining_rows_scalar
    (t o u a k r d : Nat)
    (hRows : MiddlePhase46SourceRows t o u a k r d)
    (ht : t=11 ∨ t=14 ∨ t=15) (hNoTen : o≠10)
    (hNoThirteenEleven : o=13 → t=11 → False) :
    MiddleRemainingSourceRows t o u a k r d ∧ (t=11 → o=17) := by
  rcases hRows with h10 | h13 | h17
  · exact False.elim (hNoTen h10.2.1)
  · have hHigh : t=14 ∨ t=15 := by
      rcases ht with h11 | h14 | h15
      · exact False.elim (hNoThirteenEleven h13.1 h11)
      · exact Or.inl h14
      · exact Or.inr h15
    exact ⟨Or.inl ⟨hHigh,h13⟩,fun h11 =>
      False.elim (hNoThirteenEleven h13.1 h11)⟩
  · exact ⟨Or.inr ⟨ht,h17⟩,fun _ => h17.1⟩

abbrev ElevenOneMiddleRemainingTrace (Q : Nat → List Nat) : Prop :=
  (ElevenOneMiddleActualTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠10) ∧
    MiddleRemainingActualRows Q ∧
    ((Q 49).tail.tail.tail.headD 0=11 → (Q 45).tail.tail.tail.headD 0=17)

/-- The whole b66 raw producer is the first conjunct. The new exclusion
uses the identical phase46/48 suffixes already supplied by that producer. -/
theorem eleven_one_middle_remaining_sources
    (Q : Nat → List Nat) (hMiddle : ElevenOneMiddleActualTrace Q) :
    ElevenOneMiddleRemainingTrace Q := by
  have hKeep := eleven_one_middle_ten_exclusion Q hMiddle
  have hRows : MiddlePhase46ActualRows Q := hMiddle.2.2.2.1
  have hTargets : MiddleTargets Q := hMiddle.2.2.1
  have hRest := middle_remaining_rows_scalar ((Q 49).tail.tail.tail.headD 0)
    ((Q 45).tail.tail.tail.headD 0)
    (exitCarry (Q 45).tail.tail.tail.tail.reverse 1)
    ((Q 46).tail.tail.headD 0) ((Q 47).tail.tail.headD 0)
    (exitCarry (Q 47).tail.tail.tail.reverse 1)
    ((Q 48).tail.tail.headD 0) hRows hTargets hKeep.2
    (eleven_one_middle_thirteen_eleven_impossible Q hMiddle)
  exact ⟨hKeep,hRest⟩

theorem returning_phase43_seven_eight_eleven_one_middle_remaining
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_middle_ten_exclusion Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets
  have hActual : ElevenOneMiddleActualTrace Q := hKeep.1.1.2 h11 hone hTargets
  exact eleven_one_middle_remaining_sources Q hActual

theorem returning_phase12_two_second9_seven_eight_eleven_one_middle_remaining
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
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
      MiddleTargets Q → ElevenOneMiddleRemainingTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_middle_ten_exclusion Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone hTargets
  have hActual : ElevenOneMiddleActualTrace Q := hKeep.1.1.2 h11 hone hTargets
  exact eleven_one_middle_remaining_sources Q hActual

end PhaseFortyThreeSevenEightElevenOneMiddleRemaining
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleRemaining.middle_seventeen_complete_source_rows
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleRemaining.six_phase46_head_six_zero
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleRemaining.aligned_one_one_reverse_zero_head_ne_zero
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleRemaining.phase46_six_phase48_eleven_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleRemaining.eleven_one_middle_thirteen_eleven_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleRemaining.eleven_one_middle_remaining_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleRemaining.returning_phase43_seven_eight_eleven_one_middle_remaining
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleRemaining.returning_phase12_two_second9_seven_eight_eleven_one_middle_remaining
