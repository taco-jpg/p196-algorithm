import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneNine

/-! The actual t9 phase48 cut excludes an earlier phase45 coefficient13.
The proof uses both complete maps, including terminal4 and the phase46
border. All statements remain source-only and uncompiled. -/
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix

def elevenPhase46Tail (A : List Nat) : List Nat :=
  List.zipWith (·+·) (digits A 1++[4+exitCarry A 1])
    ((1+exitCarry A.reverse 1)::(digits A.reverse 1).reverse)

def sixPhase46Tail (B : List Nat) : List Nat :=
  List.zipWith (·+·) (digits B 0++[4+exitCarry B 0])
    ((6+exitCarry B.reverse 1)::(digits B.reverse 1).reverse)

private theorem small_phase46_arithmetic (c : Nat) (hc : c≤1) :
    (11+c)/10=1 ∧ (11+c)%10=1+c ∧
      (6+c)/10=0 ∧ (6+c)%10=6+c := by
  refine ⟨?_,?_,?_,?_⟩ <;> omega

private theorem thirteen_aligned_arithmetic (u v : Nat) (hu : u≤1) (hv : v≤1) :
    (13+u)%10=3+u ∧ (6+u+v)/10=0 ∧ (7+u)%10=7+u := by
  refine ⟨?_,?_,?_⟩ <;> omega

private theorem thirteen_select_scalar
    (u r d : Nat) (hu : u≤1) (hr : r≤1)
    (hK : (8+u+r)/10=0)
    (hd : d=(8+u+1)%10+(8+u+r)%10) (hrows : d=8 ∨ d=17) :
    u=0 ∧ r=0 ∧ d=17 := by
  rcases hrows with h8 | h17
  · omega
  · refine ⟨?_,?_,h17⟩ <;> omega

private theorem seventeen_nine_head_scalar
    (l q s t : Nat) (hl : l≤18) (hq : q≤1) (ht : t≤1)
    (hL : (l+q)/10=0) (hs : s=l%10+(l+q)%10)
    (hhead : 9=(s+1)%10+(17+(s+t)/10)%10) : l≤5 := by
  have hsmall : l+q<10 := by omega
  have hsource : s=2*l+q := by omega
  have hs18 : s≤18 := by omega
  by_cases hlo : s+t<10
  · have hquot : (s+t)/10=0 := by omega
    have hs9 : s≤9 := by omega
    omega
  · have hquot : (s+t)/10=1 := by omega
    have hs9 : 9≤s := by omega
    omega

private theorem six_pad_lower (x c : Nat) : 6≤x+6+c := by omega

private theorem thirteen_phase46_head (u : Nat) (hu : u≤1) :
    (6+u+1)%10+1=8+u := by omega

theorem phase46_eleven_complete_factor (A : List Nat) (hA : bounded A) :
    sevenPhase46Residual (11::A) 1 0=11::elevenPhase46Tail A := by
  have hc : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have hs := small_phase46_arithmetic (exitCarry A.reverse 1) hc
  have hr : exitCarry (11::A).reverse 1=1 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hs.1
  unfold sevenPhase46Residual elevenPhase46Tail
  rw [hr,ffba_seven_six_zero_reverse_digits_cons 11 A 1]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,hs.2.1,
    Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add,Nat.add_zero]

theorem phase46_six_complete_factor (B : List Nat) (hB : bounded B) :
    elevenPhase46Tail (6::B)=8::sixPhase46Tail B := by
  have hc : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hs := small_phase46_arithmetic (exitCarry B.reverse 1) hc
  have hr : exitCarry (6::B).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hs.2.2.1
  unfold elevenPhase46Tail sixPhase46Tail
  rw [hr,ffba_seven_six_zero_reverse_digits_cons 6 B 1]
  simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,hs.2.2.2,
    Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.zero_add,Nat.add_zero]

/-- The empty source still contributes its full border, rather than a
default head coefficient. -/
theorem six_phase46_tail_head_lower (B L : List Nat)
    (hmap : L=sixPhase46Tail B) : 6≤L.headD 0 := by
  cases B with
  | nil =>
    have hL : L=[11] := by
      simpa only [sixPhase46Tail,digits,exitCarry,List.reverse_nil,
        List.nil_append,List.zipWith_cons_cons,List.zipWith_nil_left,
        Nat.reduceAdd] using hmap
    simpa only [hL,List.headD_cons] using (by decide : (6:Nat)≤11)
  | cons b C =>
    have hhead : L.headD 0=b%10+6+exitCarry (b::C).reverse 1 := by
      have hh := congrArg (fun D : List Nat => D.headD 0) hmap
      simpa only [sixPhase46Tail,digits,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons,Nat.add_zero,Nat.add_assoc] using hh
    rw [hhead]
    exact six_pad_lower (b%10) (exitCarry (b::C).reverse 1)

/-- The phase48 inlet is1 at17. The same source L has reverse-one0;
the terminal4 equation is retained until after nonemptiness is established. -/
theorem phase48_seventeen_nine_head_upper
    (L E R : List Nat) (hL : bounded L) (hE : bounded E) (hEne : E≠[])
    (hLr : exitCarry L.reverse 1=0) (hEword : E=aligned L 0 1)
    (hmap : eightElevenPhase48Tail 17 E=(9::R)++[4]) :
    L.headD 0≤5 := by
  have hLne : L≠[] := by
    intro hn
    apply hEne
    simpa only [hn,N152CarrySeparation.NeutralRunInverse.aligned,digits,List.reverse_nil,List.zipWith_nil_left] using hEword
  obtain ⟨l,J,hLshape⟩ := List.exists_cons_of_ne_nil hLne
  have hJ : bounded J := by
    intro x hx
    apply hL x
    rw [hLshape]
    exact List.mem_cons_of_mem l hx
  have hl : l≤18 := hL l (by rw [hLshape]; exact List.mem_cons_self)
  have hq : exitCarry J.reverse 1≤1 := exit_bound J.reverse 1 (by decide)
    (fun x hx => hJ x (List.mem_reverse.mp hx))
  have ht := ffba_seven_even_tail_bound E 0 hE (by decide)
  have hquot : (l+exitCarry J.reverse 1)/10=0 := by
    simpa only [hLshape,List.reverse_cons,exit_append,exitCarry] using hLr
  have hAligned : E.headD 0=l%10+(l+exitCarry J.reverse 1)%10 := by
    have hh := ffba_seven_even_aligned_head L E 0 1 hLne hEword
    simpa only [hLshape,List.headD_cons,List.tail_cons,Nat.add_zero] using hh
  have hEr := ffba_seven_even_reverse_head E 0 hEne
  have hfirst := ffba_seven_even_padded_head E (9::R) (17/10) 0
    ((17+exitCarry E.reverse 0)%10) (2+exitCarry E (17/10)) 4
    hEne (by intro hn; cases hn) hmap
  have hhead : 9=(E.headD 0+1)%10+
      (17+(E.headD 0+exitCarry E.tail.reverse 0)/10)%10 := by
    simpa only [List.headD_cons,Nat.reduceDiv,hEr] using hfirst.symm
  have hh := seventeen_nine_head_scalar l (exitCarry J.reverse 1) (E.headD 0)
    (exitCarry E.tail.reverse 0) hl hq ht hquot hAligned hhead
  simpa only [hLshape,List.headD_cons] using hh

/-- This obstruction uses the actual phase46 source head13, not the t9
coefficient at phase49. Both complete input equations remain premises. -/
theorem phase46_thirteen_phase48_nine_impossible
    (O A K D E R : List Nat) (d : Nat)
    (hO : bounded O) (hA : bounded A) (hK : bounded K) (hE : bounded E)
    (hKne : K≠[]) (hEne : E≠[]) (hO13 : O.headD 0=13)
    (hAword : A=aligned O 0 1) (hKr : exitCarry K.reverse 1=0)
    (hDword : D=aligned K 1 1) (hDshape : D=d::E) (hd : d=8 ∨ d=17)
    (h46 : 11::K=sevenPhase46Residual (11::A) 1 0)
    (h48 : eightElevenPhase48Tail d E=(9::R)++[4]) : False := by
  have hOne : O≠[] := by
    intro hn
    have hh : (0:Nat)=13 := by simpa only [hn,List.headD_nil] using hO13
    exact (by decide : (0:Nat)≠13) hh
  obtain ⟨o,P,hOcons⟩ := List.exists_cons_of_ne_nil hOne
  have ho : o=13 := by simpa only [hOcons,List.headD_cons] using hO13
  have hOshape : O=13::P := by simpa only [ho] using hOcons
  have hP : bounded P := by
    intro x hx
    apply hO x
    rw [hOshape]
    exact List.mem_cons_of_mem 13 hx
  let u := exitCarry P.reverse 1
  have hu : u≤1 := exit_bound P.reverse 1 (by decide)
    (fun x hx => hP x (List.mem_reverse.mp hx))
  let B := aligned P 1 1
  have hAshape : A=(6+u)::B := by
    have ha : A=aligned (13::P) 0 1 := by simpa only [hOshape] using hAword
    have hh := ha.trans (aligned_cons 13 P 0 1)
    change A=(3+(13+u)%10)::B at hh
    rw [(thirteen_aligned_arithmetic u 0 hu (by decide)).1] at hh
    simpa only [← Nat.add_assoc,Nat.reduceAdd] using hh
  have hB : bounded B := by
    intro x hx
    apply hA x
    rw [hAshape]
    exact List.mem_cons_of_mem (6+u) hx
  have hv : exitCarry B.reverse 1≤1 := exit_bound B.reverse 1 (by decide)
    (fun x hx => hB x (List.mem_reverse.mp hx))
  have hAr : exitCarry A.reverse 1=0 := by
    have hh := (thirteen_aligned_arithmetic u (exitCarry B.reverse 1) hu hv).2.1
    simpa only [hAshape,List.reverse_cons,exit_append,exitCarry] using hh
  have hKmap : K=elevenPhase46Tail A := by
    have hh := h46.trans (phase46_eleven_complete_factor A hA)
    exact (List.cons.inj hh).2
  have hKhead : K.headD 0=8+u := by
    have hh := congrArg (fun L : List Nat => L.headD 0) hKmap
    unfold elevenPhase46Tail at hh
    rw [hAr] at hh
    have heq : K.headD 0=(6+u+1)%10+1 := by
      simpa only [hAshape,digits,List.cons_append,
        List.zipWith_cons_cons,List.headD_cons,Nat.add_zero] using hh
    exact heq.trans (thirteen_phase46_head u hu)
  obtain ⟨k,L,hKcons⟩ := List.exists_cons_of_ne_nil hKne
  have hk : k=8+u := by simpa only [hKcons,List.headD_cons] using hKhead
  have hKshape : K=(8+u)::L := by simpa only [hk] using hKcons
  have hL : bounded L := by
    intro x hx
    apply hK x
    rw [hKshape]
    exact List.mem_cons_of_mem (8+u) hx
  have hr : exitCarry L.reverse 1≤1 := exit_bound L.reverse 1 (by decide)
    (fun x hx => hL x (List.mem_reverse.mp hx))
  have hKquot : (8+u+exitCarry L.reverse 1)/10=0 := by
    simpa only [hKshape,List.reverse_cons,exit_append,exitCarry] using hKr
  have hDhead : d=(8+u+1)%10+(8+u+exitCarry L.reverse 1)%10 := by
    have hh := ffba_seven_even_aligned_head K D 1 1 hKne hDword
    simpa only [hDshape,hKshape,List.headD_cons,List.tail_cons] using hh
  obtain ⟨hu0,hLr,hd17⟩ := thirteen_select_scalar u (exitCarry L.reverse 1) d
    hu hr hKquot hDhead hd
  have hK8 : K=8::L := by simpa only [hu0,Nat.add_zero] using hKshape
  have hA6 : A=6::B := by simpa only [hu0,Nat.add_zero] using hAshape
  have hLmap : L=sixPhase46Tail B := by
    have hh : 8::L=elevenPhase46Tail (6::B) := by
      simpa only [hK8,hA6] using hKmap
    rw [phase46_six_complete_factor B hB] at hh
    exact (List.cons.inj hh).2
  have hEword : E=aligned L 0 1 := by
    have hdactual : D=aligned (8::L) 1 1 := by
      simpa only [hK8] using hDword
    have hh := hdactual.trans (aligned_cons 8 L 1 1)
    have hDfull : D=17::aligned L 0 1 := by
      simpa only [hLr,Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
    have hh2 : 17::E=17::aligned L 0 1 := by
      simpa only [hd17] using hDshape.symm.trans hDfull
    exact (List.cons.inj hh2).2
  have h48actual : eightElevenPhase48Tail 17 E=(9::R)++[4] := by
    simpa only [hd17] using h48
  have hUpper := phase48_seventeen_nine_head_upper L E R hL hE hEne hLr hEword h48actual
  have hLower := six_phase46_tail_head_lower B L hLmap
  exact (by decide : ¬((6:Nat)≤5)) (Nat.le_trans hLower hUpper)

/-- The complete Q48 identity identifies D=d::E before the raw
obstruction is used. Every existing physical producer stays in hKeep. -/
theorem eleven_one_nine_phase45_not_thirteen
    (Q : Nat → List Nat) (hKeep : ElevenOneNineJoinedTrace Q) :
    ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13 := by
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
  have hn : n=11 := by
    simpa only [h47,List.tail_cons,List.headD_cons] using hn47
  have hy : y=3 := by
    simpa only [h48,List.tail_cons,List.headD_cons] using hy3
  have hKr : exitCarry K.reverse 1=0 := by
    simpa only [h47,List.tail_cons] using hKr0
  have hO13 : O.headD 0=13 := by
    simpa only [h45,List.tail_cons] using hForbidden
  obtain ⟨d,E,h48new,hE,hEne,hELen,hd,hCut48⟩ := hPhase48
  have hDshape : D=d::E := by
    have hh : 14::3::D=14::3::d::E := by
      simpa only [hy] using h48.symm.trans h48new
    exact (List.cons.inj (List.cons.inj hh).2).2
  have h46actual : 11::K=sevenPhase46Residual (11::A) 1 0 := by
    simpa only [hn] using hMap46
  have h48actual : eightElevenPhase48Tail d E=(9::Ei)++[4] := by
    simpa only [hQ49,List.tail_cons] using hCut48
  exact phase46_thirteen_phase48_nine_impossible O A K D E Ei d
    hO hA hK hE hKne hEne hO13 hAword hKr hDword hDshape hd h46actual h48actual

theorem returning_phase43_seven_eight_eleven_one_nine_phase46
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (  (  ((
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
      ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_nine Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9
  exact eleven_one_nine_phase45_not_thirteen Q (hKeep.2 h11 hone ht9)

theorem returning_phase12_two_second9_seven_eight_eleven_one_nine_phase46
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (  (  ((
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
      ElevenOneNineJoinedTrace Q ∧ (Q 45).tail.tail.tail.headD 0≠13) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_nine Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone ht9
  exact eleven_one_nine_phase45_not_thirteen Q (hKeep.2 h11 hone ht9)

end PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix.phase46_eleven_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix.phase46_six_complete_factor
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix.six_phase46_tail_head_lower
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix.phase48_seventeen_nine_head_upper
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix.phase46_thirteen_phase48_nine_impossible
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix.eleven_one_nine_phase45_not_thirteen
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix.returning_phase43_seven_eight_eleven_one_nine_phase46
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneNinePhaseFortySix.returning_phase12_two_second9_seven_eight_eleven_one_nine_phase46
