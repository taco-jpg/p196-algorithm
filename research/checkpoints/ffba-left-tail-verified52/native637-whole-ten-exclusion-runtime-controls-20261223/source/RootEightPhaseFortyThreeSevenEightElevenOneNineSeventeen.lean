import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNineOpeningRows

/-! The actual t9 branch excludes the earlier phase45 coefficient17.
The complete phase46 residual has the same low1/high1 word as the
existing shifted-nine bridge. The phase48 terminal4 is kept until its
actual following port is obtained. This source has not been compiled. -/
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
open PhaseFortyThreeSevenEightElevenOneFollowing
open PhaseFortyThreeSevenEightElevenOneThirteen
open PhaseFortyThreeSevenSixZeroLateThirteen
open PhaseFortyThreeSevenEightElevenOneNine
open PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
open PhaseFortyThreeSevenEightElevenOneNineOpeningRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_nine_seventeen_fixed_fifteen" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSameJ
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeSameJ.fifteen_carry_arithmetic))

macro "ffba_nine_seventeen_shifted_bridge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeFiveFollowing
    `UniformCapLeftTailDynamics.PhaseFortyThreeThreeFiveFollowing.shifted_nine_fourteen_bridge))

namespace PhaseFortyThreeSevenEightElevenOneNineSeventeen

private theorem five_residual_source_scalar
    (b c : Nat) (hb : b≤18) (hc : c≤1)
    (hhead : (b+1)%10+5+(b+c)/10≤5) : b=9 ∧ c=0 := by
  have hm : (b+1)%10=0 := by omega
  have hq : (b+c)/10=0 := by omega
  have hb9 : b=9 := by omega
  exact ⟨hb9,by omega⟩

private theorem five_phase48_following_scalar
    (q t s : Nat) (hq : q≤1) (ht : t≤1)
    (hs : s=5+(5+q)%10)
    (hhead : 9=(s+1)%10+(17+(s+t)/10)%10) : q=0 := by
  have hs10 : s=10+q := by omega
  have hd : (s+t)/10=1 := by omega
  have hm : (17+(s+t)/10)%10=8 := by omega
  have hl : (s+1)%10=1+q := by omega
  omega

private theorem phase46_seventeen_selected
    (o u a k r d : Nat) (hrows : ElevenPhase46SourceRows o u a k r d)
    (ho : o=17) : a=15 ∧ k=8 ∧ r=0 ∧ d=17 := by
  rcases hrows with h10 | h13 | h15 | h17
  · exact False.elim ((by decide : (10:Nat)≠17) (h10.1.symm.trans ho))
  · exact False.elim ((by decide : (13:Nat)≠17) (h13.1.symm.trans ho))
  · exact False.elim ((by decide : (15:Nat)≠17) (h15.1.symm.trans ho))
  · exact ⟨h17.2.2.1,h17.2.2.2.1,h17.2.2.2.2.1,h17.2.2.2.2.2⟩

/-- The whole residual after15 is the existing phase52 low1/high1 word.
Its last coefficient remains4 plus the actual forward carry. -/
theorem phase46_fifteen_complete_factor (B : List Nat) (hB : bounded B) :
    elevenPhase46Tail (15::B)=8::phase52FifteenResidual B := by
  have hc : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hs := ffba_nine_seventeen_fixed_fifteen (exitCarry B.reverse 1) hc
  have hr : exitCarry (15::B).reverse 1=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hs.1
  unfold elevenPhase46Tail phase52FifteenResidual
  rw [hr,ffba_seven_six_zero_reverse_digits_cons 15 B 1]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,hs.2,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add,Nat.add_zero]

/-- The upper bound identifies the full actual target as5 followed by
the old shifted-nine residual. Its following reverse-one exit is1.
The empty source contributes11, so it cannot satisfy the bound. -/
theorem phase46_fifteen_tail_five_port
    (B L : List Nat) (hB : bounded B) (hL : bounded L)
    (hmap : L=phase52FifteenResidual B) (hUpper : L.headD 0≤5) :
    L=phase52FifteenResidual B ∧ L.headD 0=5 ∧ exitCarry L.tail.reverse 1=1 := by
  refine ⟨hmap,?_⟩
  cases B with
  | nil =>
    have hLshape : L=[11] := by
      simpa only [phase52FifteenResidual,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd] using hmap
    have hbad : (11:Nat)≤5 := by
      simpa only [hLshape,List.headD_cons] using hUpper
    exact False.elim ((by decide : ¬((11:Nat)≤5)) hbad)
  | cons b C =>
    have hb : b≤18 := hB b List.mem_cons_self
    have hC : bounded C := by
      intro x hx
      exact hB x (List.mem_cons_of_mem b hx)
    have hc : exitCarry C.reverse 1≤1 := exit_bound C.reverse 1 (by decide)
      (fun x hx => hC x (List.mem_reverse.mp hx))
    have hhead : L.headD 0=(b+1)%10+5+(b+exitCarry C.reverse 1)/10 := by
      have hh := congrArg (fun P : List Nat => P.headD 0) hmap
      simpa only [phase52FifteenResidual,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,List.reverse_cons,
        exit_append,exitCarry,Nat.add_assoc] using hh
    have hsmall : (b+1)%10+5+(b+exitCarry C.reverse 1)/10≤5 := by
      rw [← hhead]
      exact hUpper
    obtain ⟨hb9,hC0⟩ := five_residual_source_scalar b (exitCarry C.reverse 1) hb hc hsmall
    let J := List.zipWith (·+·) (digits C 1++[4+exitCarry C 1])
      (9::(digits C.reverse 1).reverse)
    have hLshape : L=5::J := by
      have hm : L=phase52FifteenResidual (9::C) := by
        simpa only [hb9] using hmap
      exact hm.trans (ffba_seven_eight_leading_phase52_factor C hC0)
    have hJ : bounded J := by
      intro x hx
      apply hL x
      rw [hLshape]
      exact List.mem_cons_of_mem 5 hx
    have hbridge := ffba_nine_seventeen_shifted_bridge C hC
    change ShiftedNinePrefix.word (14::C.reverse) 6=10::J.reverse at hbridge
    have hsource : bounded (14::C.reverse) := by
      intro x hx
      rcases List.mem_cons.mp hx with hx14 | hxC
      · rcases hx14 with rfl
        decide
      · exact hC x (List.mem_reverse.mp hxC)
    have hsource0 : exitCarry (14::C.reverse) 0=0 := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hC0
    have htarget : bounded (ShiftedNinePrefix.word (14::C.reverse) 6) := by
      intro x hx
      rw [hbridge] at hx
      rcases List.mem_cons.mp hx with hx10 | hxJ
      · rcases hx10 with rfl
        decide
      · exact hJ x (List.mem_reverse.mp hxJ)
    have hone := ShiftedNinePrefix.source_zero_target_one
      (14::C.reverse) 6 hsource hsource0 htarget
    have hJ1 : exitCarry J.reverse 1=1 := by
      simpa only [hbridge,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hone
    exact ⟨by simpa only [hLshape,List.headD_cons],
      by simpa only [hLshape,List.tail_cons] using hJ1⟩

/-- The true phase48 inlet at17 is1. Its full terminal4 equation forces
the contrary following reverse-one exit when the same L has head5. -/
theorem phase48_seventeen_five_following_zero
    (L E R : List Nat) (hL : bounded L) (hE : bounded E) (hEne : E≠[])
    (hL5 : L.headD 0=5) (hEword : E=aligned L 0 1)
    (hmap : eightElevenPhase48Tail 17 E=(9::R)++[4]) :
    exitCarry L.tail.reverse 1=0 := by
  have hLne : L≠[] := by
    intro hn
    have hbad : (0:Nat)=5 := by simpa only [hn,List.headD_nil] using hL5
    exact (by decide : (0:Nat)≠5) hbad
  obtain ⟨l,J,hLcons⟩ := List.exists_cons_of_ne_nil hLne
  have hl5 : l=5 := by simpa only [hLcons,List.headD_cons] using hL5
  have hLshape : L=5::J := by simpa only [hl5] using hLcons
  have hJ : bounded J := by
    intro x hx
    apply hL x
    rw [hLshape]
    exact List.mem_cons_of_mem 5 hx
  have hq : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have ht := ffba_seven_even_tail_bound E 0 hE (by decide)
  have hAligned : E.headD 0=5+(5+exitCarry J.reverse 1)%10 := by
    have hh := ffba_seven_even_aligned_head L E 0 1 hLne hEword
    simpa only [hLshape,List.headD_cons,List.tail_cons,Nat.add_zero,
      Nat.reduceMod] using hh
  have hEr := ffba_seven_even_reverse_head E 0 hEne
  have hfirst := ffba_seven_even_padded_head E (9::R) (17/10) 0
    ((17+exitCarry E.reverse 0)%10) (2+exitCarry E (17/10)) 4
    hEne (by intro hn; cases hn) hmap
  have hhead : 9=(E.headD 0+1)%10+
      (17+(E.headD 0+exitCarry E.tail.reverse 0)/10)%10 := by
    simpa only [List.headD_cons,Nat.reduceDiv,hEr] using hfirst.symm
  have hq0 := five_phase48_following_scalar (exitCarry J.reverse 1)
    (exitCarry E.tail.reverse 0) (E.headD 0) hq ht hAligned hhead
  simpa only [hLshape,List.tail_cons] using hq0

/-- The complete phase46 and phase48 maps act on the identical L/E.
No independent carry compatibility or omitted terminal is used. -/
theorem phase46_fifteen_phase48_nine_impossible
    (A K D E R : List Nat) (hA : bounded A) (hK : bounded K) (hE : bounded E)
    (hEne : E≠[]) (hA15 : A.headD 0=15) (hK8 : K.headD 0=8)
    (hKr : exitCarry K.tail.reverse 1=0)
    (hDword : D=aligned K 1 1) (hDshape : D=17::E)
    (h46 : 11::K=sevenPhase46Residual (11::A) 1 0)
    (h48 : eightElevenPhase48Tail 17 E=(9::R)++[4]) : False := by
  have hAne : A≠[] := by
    intro hn
    have hbad : (0:Nat)=15 := by simpa only [hn,List.headD_nil] using hA15
    exact (by decide : (0:Nat)≠15) hbad
  have hKne : K≠[] := by
    intro hn
    have hbad : (0:Nat)=8 := by simpa only [hn,List.headD_nil] using hK8
    exact (by decide : (0:Nat)≠8) hbad
  obtain ⟨a,B,hAcons⟩ := List.exists_cons_of_ne_nil hAne
  obtain ⟨k,L,hKcons⟩ := List.exists_cons_of_ne_nil hKne
  have ha15 : a=15 := by simpa only [hAcons,List.headD_cons] using hA15
  have hk8 : k=8 := by simpa only [hKcons,List.headD_cons] using hK8
  have hAshape : A=15::B := by simpa only [ha15] using hAcons
  have hKshape : K=8::L := by simpa only [hk8] using hKcons
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem 15 hx
  have hL : bounded L := by
    intro x hx
    apply hK x
    rw [hKshape]
    exact List.mem_cons_of_mem 8 hx
  have hLr : exitCarry L.reverse 1=0 := by
    simpa only [hKshape,List.tail_cons] using hKr
  have hKmap : K=elevenPhase46Tail A := by
    have hh := h46.trans (phase46_eleven_complete_factor A hA)
    exact (List.cons.inj hh).2
  have hLmap : L=phase52FifteenResidual B := by
    have hh : 8::L=elevenPhase46Tail (15::B) := by
      simpa only [hKshape,hAshape] using hKmap
    rw [phase46_fifteen_complete_factor B hB] at hh
    exact (List.cons.inj hh).2
  have hEword : E=aligned L 0 1 := by
    have hdactual : D=aligned (8::L) 1 1 := by
      simpa only [hKshape] using hDword
    have hh := hdactual.trans (aligned_cons 8 L 1 1)
    have hDfull : D=17::aligned L 0 1 := by
      simpa only [hLr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
    exact (List.cons.inj (hDshape.symm.trans hDfull)).2
  have hUpper := phase48_seventeen_nine_head_upper L E R hL hE hEne hLr hEword h48
  have hOne := phase46_fifteen_tail_five_port B L hB hL hLmap hUpper
  have hZero := phase48_seventeen_five_following_zero L E R hL hE hEne
    hOne.2.1 hEword h48
  exact Nat.zero_ne_one (hZero.symm.trans hOne.2.2)

/-- The shared four-row producer selects15/8/0/17 from the actual
phase45 head17. The phase48 suffix is identified by the complete Q48
equality before either residual is used. -/
theorem eleven_one_nine_phase45_not_seventeen
    (Q : Nat → List Nat) (hKeep : ElevenOneNineJoinedTrace Q) :
    ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠17 := by
  refine ⟨hKeep,?_⟩
  intro hForbidden
  have hEarlier : ElevenOneEarlierSources Q := hKeep.1.2.1
  have hEven : SevenEvenOpeningTrace Q := hEarlier.2.1
  have hEight : SevenEightOpeningFacts Q := hEarlier.2.2.1
  have hPhase48 : SevenEightElevenPhase48Trace Q := hEarlier.2.2.2
  obtain ⟨Ei,Di,Ci,Fi,Hi,hQ49,_⟩ := hKeep.2.2
  obtain ⟨w,q,n,r,y,e,h,O,A,K,D,R,
    h45,h46,h47,h48,h49,hO,hA,hK,hD,hR,hOne,hAne,hKne,hDne,hRne,
    hqdef,hrdef,hedef,hqb,hrb,heb,hOf,hKf,hRf,hAword,hDword,
    hMap46,hMap48,hAO,hKO,hDK,hRK,hrows⟩ := hEven
  obtain ⟨hw5,hLset,hM9,hMr0,hPr1,hn46,hn47,hKr0,hy3,hYr0,hRr⟩ := hEight
  have hn : n=11 := by simpa only [h47,List.tail_cons,List.headD_cons] using hn47
  have hy : y=3 := by simpa only [h48,List.tail_cons,List.headD_cons] using hy3
  have hOr : exitCarry O.reverse 1=1 := by simpa only [h45,List.tail_cons] using hPr1
  have hKr : exitCarry K.reverse 1=0 := by simpa only [h47,List.tail_cons] using hKr0
  have hO17 : O.headD 0=17 := by simpa only [h45,List.tail_cons] using hForbidden
  obtain ⟨d,E,h48new,hE,hEne,hELen,hd,hCut48⟩ := hPhase48
  have hDshape : D=d::E := by
    have hh : 14::3::D=14::3::d::E := by simpa only [hy] using h48.symm.trans h48new
    exact (List.cons.inj (List.cons.inj hh).2).2
  have hDset : D.headD 0=8 ∨ D.headD 0=17 := by
    simpa only [hDshape,List.headD_cons] using hd
  have h46actual : 11::K=sevenPhase46Residual (11::A) 1 0 := by
    simpa only [hn] using hMap46
  have hraw := phase46_eleven_aligned_source_rows O A K D hO hA hK
    hOne hAne hKne hOr hKr hAword hDword h46actual hDset
  obtain ⟨hA15,hK8,hKtail0,hD17⟩ := phase46_seventeen_selected
    (O.headD 0) (exitCarry O.tail.reverse 1) (A.headD 0) (K.headD 0)
    (exitCarry K.tail.reverse 1) (D.headD 0) hraw.2.2.2 hO17
  have hd17 : d=17 := by simpa only [hDshape,List.headD_cons] using hD17
  have hDshape17 : D=17::E := by simpa only [hd17] using hDshape
  have h48actual : eightElevenPhase48Tail 17 E=(9::Ei)++[4] := by
    simpa only [hd17,hQ49,List.tail_cons] using hCut48
  exact phase46_fifteen_phase48_nine_impossible A K D E Ei hA hK hE hEne
    hA15 hK8 hKtail0 hDword hDshape17 h46actual h48actual

def NinePhase46TwoRows (o u a k r d : Nat) : Prop :=
  (o=10 ∧ u=1 ∧ a=1 ∧ k=3 ∧ r=1 ∧ d=8) ∨
  (o=15 ∧ u=0 ∧ a=10 ∧ k=3 ∧ r=1 ∧ d=8)

abbrev NinePhase46TwoActualRows (Q : Nat → List Nat) : Prop :=
  NinePhase46TwoRows ((Q 45).tail.tail.tail.headD 0)
    (exitCarry (Q 45).tail.tail.tail.tail.reverse 1)
    ((Q 46).tail.tail.headD 0) ((Q 47).tail.tail.headD 0)
    (exitCarry (Q 47).tail.tail.tail.reverse 1) ((Q 48).tail.tail.headD 0)

theorem eleven_one_nine_phase46_two_rows
    (Q : Nat → List Nat) (hNine : ElevenOneNineJoinedTrace Q) :
    ((ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) ∧
      (ElevenOneEarlierSources Q ∧ ElevenPhase46ActualRows Q) ∧
      NinePhase46ActualRows Q) ∧
      (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q := by
  have hPrior := eleven_one_nine_phase46_three_rows Q hNine
  have hExcluded := eleven_one_nine_phase45_not_seventeen Q hNine
  refine ⟨hPrior,hExcluded.2,?_⟩
  have hThree := hPrior.2.2
  unfold NinePhase46ActualRows NinePhase46SourceRows at hThree
  unfold NinePhase46TwoActualRows NinePhase46TwoRows
  rcases hThree with h10 | h15 | h17
  · exact Or.inl h10
  · exact Or.inr h15
  · exact False.elim (hExcluded.2 h17.1)

theorem returning_phase43_seven_eight_eleven_one_nine_phase46_two_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (  (  (  ((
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
          (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_nine_phase46 Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9
  exact eleven_one_nine_phase46_two_rows Q ((hKeep.2 h11 hone ht9).1)

theorem returning_phase12_two_second9_seven_eight_eleven_one_nine_phase46_two_rows
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (  (  (  ((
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
          (Q 45).tail.tail.tail.headD 0≠17 ∧ NinePhase46TwoActualRows Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_nine_phase46 Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9
  exact eleven_one_nine_phase46_two_rows Q ((hKeep.2 h11 hone ht9).1)

end PhaseFortyThreeSevenEightElevenOneNineSeventeen
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineSeventeen.phase46_fifteen_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineSeventeen.phase46_fifteen_tail_five_port
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineSeventeen.phase48_seventeen_five_following_zero
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineSeventeen.phase46_fifteen_phase48_nine_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineSeventeen.eleven_one_nine_phase45_not_seventeen
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineSeventeen.eleven_one_nine_phase46_two_rows
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineSeventeen.returning_phase43_seven_eight_eleven_one_nine_phase46_two_rows
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNineSeventeen.returning_phase12_two_second9_seven_eight_eleven_one_nine_phase46_two_rows
