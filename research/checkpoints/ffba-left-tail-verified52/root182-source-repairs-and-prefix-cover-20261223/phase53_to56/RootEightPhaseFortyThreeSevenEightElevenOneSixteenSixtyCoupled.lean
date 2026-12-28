import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteen
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThreeSixtySources
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSevenSixtyRefined

/-! Couple the accepted t16 producer to the accepted ThreeSixty source
on the SAME actual Q53. The complete phase54 word and terminal2 stay
visible, and both original traces and both physical parent results are
retained. These are necessary correlated rows, not an exclusion. -/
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

namespace PhaseFortyThreeSevenEightElevenOneSixteenSixtyCoupled

def SixteenSixtyRows (q r v b u n : Nat) : Prop :=
  (q=0 ∧ r=0 ∧ v=6 ∧ b=8 ∧ u≤1 ∧ n=17+u) ∨
  ((q=1 ∨ (q=0 ∧ r=1)) ∧ v=7 ∧ b=9 ∧ u=0 ∧ n=9)

private theorem sixteen_sixty_scalar (q r u v b n : Nat)
    (hq : q≤1) (hr : r≤1) (hu : u≤1)
    (hv : v=6+(9+q+r)/10) (hb : b=8+(9+q+r)/10)
    (hzero : (b+u)/10=0) (hn : n=(b+1)%10+(b+u)%10) :
    SixteenSixtyRows q r v b u n := by
  have hqc : q=0 ∨ q=1 := by omega
  have hrc : r=0 ∨ r=1 := by omega
  have huc : u=0 ∨ u=1 := by omega
  rcases hqc with rfl | rfl <;>
    rcases hrc with rfl | rfl <;>
    rcases huc with rfl | rfl <;>
    simp_all [SixteenSixtyRows]

/-- The complete map fixes the following head. Its proof first retains
the actual nonempty V; B cannot be empty after its head is identified. -/
theorem eleven_phase54_following_head
    (V B : List Nat) (c : Nat) (hc : c≤1)
    (hV : bounded V) (hVne : V≠[]) (hv : V.headD 0=6+c)
    (hmap : phase54Prefix (11::V)=11::B) :
    B≠[] ∧ B.headD 0=8+c ∧ exitCarry V.reverse 0=0 := by
  have ht := ffba_seven_even_tail_bound V 0 hV (by decide)
  have hreverse := ffba_seven_even_reverse_head V 0 hVne
  have hVr : exitCarry V.reverse 0=0 := by
    rw [hreverse,hv]
    omega
  have hdigits :
      (digits (11::V).reverse 0).reverse=
        ((11+exitCarry V.reverse 0)%10)::(digits V.reverse 0).reverse := by
    simp only [List.reverse_cons,digits_append,digits,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.append_nil,
      List.singleton_append]
  have hfull := hmap
  unfold phase54Prefix at hfull
  rw [hdigits] at hfull
  have hh := congrArg (fun A : List Nat => A.tail.headD 0) hfull
  obtain ⟨v,W,hVshape⟩ := List.exists_cons_of_ne_nil hVne
  have hhead :
      B.headD 0=(V.headD 0+1)%10+(11+exitCarry V.reverse 0)%10 := by
    simpa only [hVshape,digits,List.cons_append,List.zipWith_cons_cons,
      List.tail_cons,List.headD_cons,Nat.reduceAdd,Nat.reduceDiv] using hh.symm
  have hBhead : B.headD 0=8+c := by
    rw [hv,hVr] at hhead
    omega
  have hBne : B≠[] := by
    intro hz
    have hbad := hBhead
    simp only [hz,List.headD_nil] at hbad
    omega
  exact ⟨hBne,hBhead,hVr⟩

/-- All ports in these rows belong to H, V and B in the retained full
word equations. H may be empty here; V and B nonemptiness are derived. -/
theorem sixteen_three_sixty_word_rows
    (H V B : List Nat) (q : Nat) (hq : q≤1)
    (hH : bounded H) (hV : bounded V) (hB : bounded B)
    (hVdef : V=N152CarrySeparation.NeutralRunInverse.aligned
      (13::(9+q)::H) 0 1)
    (hmap : phase54Prefix (11::V)=11::B)
    (hBr : exitCarry B.reverse 0=0) :
    ∃ (r c u : Nat),
      r=exitCarry H.reverse 1 ∧ c=(9+q+r)/10 ∧
      u=exitCarry B.tail.reverse 0 ∧
      r≤1 ∧ c≤1 ∧ u≤1 ∧ V≠[] ∧ B≠[] ∧
      V.headD 0=6+c ∧ B.headD 0=8+c ∧
      exitCarry V.reverse 0=0 ∧
      phase54Prefix (11::V)=11::B ∧
      SixteenSixtyRows q r (V.headD 0) (B.headD 0) u
        (N152CarrySeparation.NeutralRunInverse.aligned B 1 0).headD 0 := by
  let r := exitCarry H.reverse 1
  let c := (9+q+r)/10
  let u := exitCarry B.tail.reverse 0
  have hr : r≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hc : c≤1 := by dsimp only [c]; omega
  have hrev : exitCarry ((9+q)::H).reverse 1=c := by
    simp only [List.reverse_cons,exit_append,exitCarry,c,r]
  have hfront : (13+0)%10+(13+c)%10=6+c := by omega
  have hVword :
      V=(6+c)::N152CarrySeparation.NeutralRunInverse.aligned
        ((9+q)::H) 1 1 := by
    rw [hVdef,aligned_cons,hrev,hfront] <;> rfl
  have hVne : V≠[] := by
    intro hz
    have hbad := hVword.symm.trans hz
    cases hbad
  have hv : V.headD 0=6+c := by
    simp only [hVword,List.headD_cons]
  obtain ⟨hBne,hb,hVr⟩ :=
    eleven_phase54_following_head V B c hc hV hVne hv hmap
  have hu : u≤1 := ffba_seven_even_tail_bound B 0 hB (by decide)
  have hzero : (B.headD 0+u)/10=0 :=
    (ffba_seven_even_reverse_head B 0 hBne).symm.trans hBr
  have hn :
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 0).headD 0=
        (B.headD 0+1)%10+(B.headD 0+u)%10 :=
    ffba_seven_even_aligned_head B
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 0) 1 0 hBne rfl
  have hrows := sixteen_sixty_scalar q r u (V.headD 0) (B.headD 0)
    (N152CarrySeparation.NeutralRunInverse.aligned B 1 0).headD 0
    hq hr hu hv hb hzero hn
  exact ⟨r,c,u,rfl,rfl,rfl,hr,hc,hu,hVne,hBne,hv,hb,hVr,hmap,hrows⟩

abbrev SixteenSixtyCoupledTrace (Q : Nat → List Nat) : Prop :=
  ∃ (H V B : List Nat) (q r c u : Nat),
    Q 53=9::5::13::(9+q)::H ∧ Q 54=(11::V)++[2] ∧
    Q 55=11::B ∧
    Q 56=3::N152CarrySeparation.NeutralRunInverse.aligned B 1 0 ∧
    bounded H ∧ bounded V ∧ bounded B ∧ H≠[] ∧ V≠[] ∧ B≠[] ∧
    q≤1 ∧ r≤1 ∧ c≤1 ∧ u≤1 ∧
    r=exitCarry H.reverse 1 ∧ c=(9+q+r)/10 ∧
    u=exitCarry B.tail.reverse 0 ∧
    V=N152CarrySeparation.NeutralRunInverse.aligned (13::(9+q)::H) 0 1 ∧
    exitCarry V.reverse 0=0 ∧ exitCarry B.reverse 0=0 ∧ exitCarry B 1=0 ∧
    phase54Prefix (11::V)=11::B ∧ B.length=V.length+1 ∧
    V.headD 0=6+c ∧ B.headD 0=8+c ∧
    SixteenSixtyRows q r ((Q 54).tail.headD 0) ((Q 55).tail.headD 0) u
      ((Q 56).tail.headD 0)

/-- Both complete accepted traces are retained before their witnesses
are projected. Their literal Q53 equalities identify S and T. Only the
already proved ThreeSixtyRows disjunction is used to select a=11,d=3. -/
theorem sixteen_three_sixty_coupled
    (Q : Nat → List Nat) (hSixteen : ElevenOneSixteenTrace Q)
    (hSixty : ThreeSixtySourceTrace Q) :
    ElevenOneSixteenTrace Q ∧ ThreeSixtySourceTrace Q ∧
      SixteenSixtyCoupledTrace Q := by
  have hKeepSixteen := hSixteen
  have hKeepSixty := hSixty
  obtain ⟨E,D,C,F,H,q,k,r0,h49,h50,h51,h52,h53,
    hE,hD,hC,hF,hH,hEne,hDne,hCne,hFne,hHne,hDdef,hFdef,hEr,hEf,
    hqdef,hkdef,hr0def,hq,hk,hr0,h13Dr,h15Fr,hHf,
    hDE,hCD,hFC,hHF,hmap50,hmap52,hcarryRows⟩ := hSixteen
  obtain ⟨z,s,t,qb,a,d,R,X,J,Y,S,T,V,B,g49,g50,g51,g52,g53,hSshape,
    h54,h55,h56,hR,hX,hJ,hY,hS,hT,hTne,hV,hB,hBne,
    htdef,hqbdef,hSr,hTf,hBf,hVdef,hadef,hddef,hmap54,hBlen,
    gmap50,gmap52,hRows,hRows52,hRows50⟩ := hSixty
  have hSword : S=5::13::(9+q)::H :=
    (List.cons.inj (g53.symm.trans h53)).2
  have hcons : s::T=5::13::(9+q)::H := hSshape.symm.trans hSword
  have hs : s=5 := (List.cons.inj hcons).1
  have hTword : T=13::(9+q)::H := (List.cons.inj hcons).2
  have hselected : t=1 ∧ qb=0 ∧ a=11 ∧ d=3 := by
    rcases hRows with h5 | h70 | h701 | h711
    · exact h5.2
    · have hbad : s=7 := h70.1
      omega
    · have hbad : s=7 := h701.1
      omega
    · have hbad : s=7 := h711.1
      omega
  have hBr : exitCarry B.reverse 0=0 := hqbdef.symm.trans hselected.2.1
  have hVactual :
      V=N152CarrySeparation.NeutralRunInverse.aligned (13::(9+q)::H) 0 1 := by
    simpa only [hTword] using hVdef
  have h54actual : Q 54=(11::V)++[2] := by
    simpa only [hselected.2.2.1] using h54
  have h55actual : Q 55=11::B := by
    simpa only [hselected.2.2.1] using h55
  have h56actual :
      Q 56=3::N152CarrySeparation.NeutralRunInverse.aligned B 1 0 := by
    simpa only [hselected.2.2.2] using h56
  have hmap : phase54Prefix (11::V)=11::B := by
    simpa only [hselected.2.2.1] using hmap54
  obtain ⟨r,c,u,hrdef,hcdef,hudef,hr,hc,hu,hVne,hBne',hv,hb,hVr,hfull,hrows⟩ :=
    sixteen_three_sixty_word_rows H V B q hq hH hV hB hVactual hmap hBr
  have h54head : (Q 54).tail.headD 0=V.headD 0 := by
    obtain ⟨v,W,hVshape⟩ := List.exists_cons_of_ne_nil hVne
    simp only [h54actual,hVshape,List.cons_append,List.tail_cons,List.headD_cons]
  have h55head : (Q 55).tail.headD 0=B.headD 0 := by
    simp only [h55actual,List.tail_cons]
  have h56head :
      (Q 56).tail.headD 0=
        (N152CarrySeparation.NeutralRunInverse.aligned B 1 0).headD 0 := by
    simp only [h56actual,List.tail_cons]
  have hactualRows :
      SixteenSixtyRows q r ((Q 54).tail.headD 0) ((Q 55).tail.headD 0) u
        ((Q 56).tail.headD 0) := by
    simpa only [h54head,h55head,h56head] using hrows
  exact ⟨hKeepSixteen,hKeepSixty,H,V,B,q,r,c,u,
    h53,h54actual,h55actual,h56actual,hH,hV,hB,hHne,hVne,hBne',
    hq,hr,hc,hu,hrdef,hcdef,hudef,hVactual,hVr,hBr,hBf,
    hfull,hBlen,hv,hb,hactualRows⟩

/-- The entire original physical result remains the first conjunct. -/
theorem returning_phase43_seven_eight_eleven_one_sixteen_sixty
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (  (((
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
      ElevenOneSixteenTrace Q ∧ ThreeSixtySourceTrace Q ∧
        SixteenSixtyCoupledTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_sixteen Q h hsix hp hk7 h8
  have hLate := returning_phase43_seven_seven_sixty_refined Q h hsix hp hk7
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  exact sixteen_three_sixty_coupled Q (hKeep.2 h11 hone h16) hLate.2.2.2


/-- The entire original physical result remains the first conjunct. -/
theorem returning_phase12_two_second9_seven_eight_eleven_one_sixteen_sixty
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (  (((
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
      ElevenOneSixteenTrace Q ∧ ThreeSixtySourceTrace Q ∧
        SixteenSixtyCoupledTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_sixteen Q h P hrow12 h9 hk7 h8
  have hLate := returning_phase12_two_second9_seven_seven_sixty_refined Q h P hrow12 h9 hk7
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  exact sixteen_three_sixty_coupled Q (hKeep.2 h11 hone h16) hLate.2.2.2

#print axioms eleven_phase54_following_head
#print axioms sixteen_three_sixty_word_rows
#print axioms sixteen_three_sixty_coupled
#print axioms returning_phase43_seven_eight_eleven_one_sixteen_sixty
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_sixteen_sixty
end PhaseFortyThreeSevenEightElevenOneSixteenSixtyCoupled
end UniformCapLeftTailDynamics
