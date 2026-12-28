import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightSixteenLateOpeningSources

/-! Actual phase40/42/44 pullback of the late-opening restriction.
All terminal words, actual suffixes and carry ports are retained. Native pending. -/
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
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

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

namespace PhaseFortyThreeSevenEightSixteenLateEarlierHeads

def LateEarlierHeadRows (w z a r e v : Nat) : Prop :=
  (w=10 ∧ z=1 ∧ a=3 ∧ r=0 ∧ e=6 ∧ v=8) ∨
  (w=11 ∧ z=3 ∧ a=5 ∧ r=0 ∧ e=10 ∧ v=3) ∨
  (w=11 ∧ z=3 ∧ a=5 ∧ r=1 ∧ e=11 ∧ v=4) ∨
  (w=12 ∧ z=5 ∧ a=7 ∧ r=1 ∧ e=15 ∧ v=8)

private theorem late_earlier_head_scalar
    (w t z q a r e s v : Nat)
    (hw12 : w≤12) (ht : t≤1) (hq : q≤1) (hr : r≤1) (hs : s≤1)
    (hwr : (w+t)/10=1)
    (hz : z=(w+1)%10+(w+t)%10)
    (ha : a=z%10+2+(z+q)/10)
    (har : (a+r)/10=0)
    (he : e=a%10+(a+r)%10)
    (hv : v=(e+1)%10+1+(e+s)/10)
    (hvs : v=3 ∨ v=4 ∨ v=8) :
    t=0 ∧ LateEarlierHeadRows w z a r e v := by
  have hwSet : w=9 ∨ w=10 ∨ w=11 ∨ w=12 := by omega
  have htSet : t=0 ∨ t=1 := by omega
  have hqSet : q=0 ∨ q=1 := by omega
  have hrSet : r=0 ∨ r=1 := by omega
  have hsSet : s=0 ∨ s=1 := by omega
  rcases hwSet with rfl | rfl | rfl | rfl <;>
    rcases htSet with rfl | rfl <;> rcases hqSet with rfl | rfl <;>
    rcases hrSet with rfl | rfl <;> rcases hsSet with rfl | rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hz
  all_goals rcases hz with rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at ha
  all_goals rcases ha with rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at he
  all_goals rcases he with rfl
  all_goals simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hv
  all_goals rcases hv with rfl
  all_goals (simp [LateEarlierHeadRows] at hwr har hvs ⊢ <;> omega)

/-- The complete phase40 terminal10 equation bounds its actual next suffix head. -/
theorem eleven_phase40_tail_head_upper
    (f : Nat) (G W : List Nat) (hf : f=2 ∨ f=11)
    (hG : bounded G) (hWne : W≠[])
    (h40 : elevenFollowingPhase40 8 (f::G)=(10::W)++[10]) :
    G≠[] ∧ W.headD 0≤12 ∧ (f=11 → W.headD 0≤11) := by
  obtain ⟨w,T,hWshape⟩ := List.exists_cons_of_ne_nil hWne
  have hGne : G≠[] := by
    intro hnil
    have hh := congrArg List.length h40
    simp [hnil,hWshape,elevenFollowingPhase40,digits,exitCarry] at hh <;> omega
  obtain ⟨g,D,hGshape⟩ := List.exists_cons_of_ne_nil hGne
  have hg : g≤18 := hG g (by rw [hGshape]; exact List.mem_cons_self)
  have hD : bounded D := fun x hx =>
    hG x (by rw [hGshape]; exact List.mem_cons_of_mem g hx)
  have hq : exitCarry D.reverse 1≤1 := exit_bound D.reverse 1 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hw : w=(g+f/10)%10+(f+(g+exitCarry D.reverse 1)/10)%10 := by
    have hh := congrArg (fun X : List Nat => X.tail.headD 0) h40
    simpa only [hGshape,hWshape,elevenFollowingPhase40,digits,exitCarry,
      List.reverse_cons,exit_append,digits_append,List.reverse_append,List.reverse_nil,
      List.nil_append,List.append_nil,List.cons_append,List.singleton_append,
      List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
      Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero] using hh.symm
  have hq1 : (g+exitCarry D.reverse 1)/10≤1 := by omega
  rcases hf with hf2 | hf11
  · have hlow : g%10<10 := Nat.mod_lt _ (by decide)
    have hhigh : (2+(g+exitCarry D.reverse 1)/10)%10≤3 := by omega
    have hw12 : w≤12 := by
      simp only [hf2,Nat.reduceDiv,Nat.add_zero] at hw
      omega
    refine ⟨hGne,?_,?_⟩
    · simpa only [hWshape,List.headD_cons] using hw12
    · intro h11
      omega
  · have hlow : (g+1)%10<10 := Nat.mod_lt _ (by decide)
    have hhigh : (11+(g+exitCarry D.reverse 1)/10)%10≤2 := by omega
    have hw11 : w≤11 := by
      simp only [hf11,Nat.reduceDiv] at hw
      omega
    refine ⟨hGne,?_,?_⟩
    · simpa only [hWshape,List.headD_cons] using (show w≤12 by omega)
    · intro _
      simpa only [hWshape,List.headD_cons] using hw11

abbrev LateEarlierHeadFacts (f : Nat) (G W Z R E V : List Nat) : Prop :=
  elevenFollowingPhase40 8 (f::G)=(10::W)++[10] ∧
  Z=aligned W 1 1 ∧
  elevenFollowingPhase42 (2::Z)=(5::R)++[4] ∧
  E=aligned R 0 0 ∧ thirteenElevenPhase44Tail E=V++[16] ∧
  G≠[] ∧ W≠[] ∧ Z≠[] ∧
  exitCarry W.tail.reverse 1=0 ∧
  LateEarlierHeadRows (W.headD 0) (Z.headD 0) (R.headD 0)
    (exitCarry R.tail.reverse 0) (E.headD 0) (V.headD 0) ∧
  (W.headD 0=10 ∨ W.headD 0=11 ∨ W.headD 0=12) ∧
  (Z.headD 0=1 ∨ Z.headD 0=3 ∨ Z.headD 0=5) ∧
  (R.headD 0=3 ∨ R.headD 0=5 ∨ R.headD 0=7) ∧
  (W.headD 0=12 → f=2)

/-- A same-word pullback through the full phase40,42,44 equations. -/
theorem late_earlier_head_sources
    (f : Nat) (G W Z R E V : List Nat)
    (hf : f=2 ∨ f=11)
    (hG : bounded G) (hW : bounded W) (hZ : bounded Z)
    (hR : bounded R) (hE : bounded E)
    (hRne : R≠[]) (hVne : V≠[])
    (hWr : exitCarry W.reverse 1=1) (hRr : exitCarry R.reverse 0=0)
    (h40 : elevenFollowingPhase40 8 (f::G)=(10::W)++[10])
    (hZword : Z=aligned W 1 1)
    (h42 : elevenFollowingPhase42 (2::Z)=(5::R)++[4])
    (hEword : E=aligned R 0 0)
    (h44 : thirteenElevenPhase44Tail E=V++[16])
    (hVset : V.headD 0=3 ∨ V.headD 0=4 ∨ V.headD 0=8) :
    LateEarlierHeadFacts f G W Z R E V := by
  obtain ⟨a,L,hRshape⟩ := List.exists_cons_of_ne_nil hRne
  have hZne : Z≠[] := by
    intro hnil
    have hh := congrArg List.length h42
    simp [hnil,hRshape,elevenFollowingPhase42,digits,exitCarry] at hh <;> omega
  have hWne : W≠[] := by
    intro hnil
    have hZnil : Z=[] := by simpa only [hnil,N152CarrySeparation.NeutralRunInverse.aligned,digits,
      List.reverse_nil,List.zipWith_nil_left] using hZword
    exact hZne hZnil
  have hUpper := eleven_phase40_tail_head_upper f G W hf hG hWne h40
  obtain ⟨w,T,hWshape⟩ := List.exists_cons_of_ne_nil hWne
  obtain ⟨z,K,hZshape⟩ := List.exists_cons_of_ne_nil hZne
  obtain ⟨v,N,hVshape⟩ := List.exists_cons_of_ne_nil hVne
  have hT : bounded T := fun x hx =>
    hW x (by rw [hWshape]; exact List.mem_cons_of_mem w hx)
  have hK : bounded K := fun x hx =>
    hZ x (by rw [hZshape]; exact List.mem_cons_of_mem z hx)
  have hL : bounded L := fun x hx =>
    hR x (by rw [hRshape]; exact List.mem_cons_of_mem a hx)
  have ht : exitCarry T.reverse 1≤1 := exit_bound T.reverse 1 (by decide)
    (fun x hx => hT x (List.mem_reverse.mp hx))
  have hq : exitCarry K.reverse 0≤1 := exit_bound K.reverse 0 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  have hr : exitCarry L.reverse 0≤1 := exit_bound L.reverse 0 (by decide)
    (fun x hx => hL x (List.mem_reverse.mp hx))
  have hwr : (w+exitCarry T.reverse 1)/10=1 := by
    simpa only [hWshape,List.reverse_cons,exit_append,exitCarry] using hWr
  have har : (a+exitCarry L.reverse 0)/10=0 := by
    simpa only [hRshape,List.reverse_cons,exit_append,exitCarry] using hRr
  have hz : z=(w+1)%10+(w+exitCarry T.reverse 1)%10 := by
    simpa only [hZshape,hWshape,aligned_cons,List.headD_cons] using
      congrArg (fun X : List Nat => X.headD 0) hZword
  have ha0 : a=z%10+(2+(z+exitCarry K.reverse 0)/10)%10 := by
    have hh := congrArg (fun X : List Nat => X.tail.headD 0) h42
    simpa only [hZshape,hRshape,elevenFollowingPhase42,digits,exitCarry,
      List.reverse_cons,exit_append,digits_append,List.reverse_append,List.reverse_nil,
      List.nil_append,List.append_nil,List.cons_append,List.singleton_append,
      List.zipWith_cons_cons,List.tail_cons,List.headD_cons,
      Nat.reduceDiv,Nat.reduceAdd,Nat.add_zero] using hh.symm
  have hz18 : z≤18 := hZ z (by rw [hZshape]; exact List.mem_cons_self)
  have hsmall : 2+(z+exitCarry K.reverse 0)/10<10 := by omega
  have ha : a=z%10+2+(z+exitCarry K.reverse 0)/10 := by
    rw [Nat.mod_eq_of_lt hsmall] at ha0
    omega
  let e := a%10+(a+exitCarry L.reverse 0)%10
  let D := aligned L (a/10) 0
  have hEshape : E=e::D := by
    simpa only [hRshape,aligned_cons,Nat.add_zero,e,D] using hEword
  have hD : bounded D := fun x hx =>
    hE x (by rw [hEshape]; exact List.mem_cons_of_mem e hx)
  have hs : exitCarry D.reverse 0≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hv : v=(e+1)%10+1+(e+exitCarry D.reverse 0)/10 := by
    have hh := congrArg (fun X : List Nat => X.headD 0) h44
    have hh' : v=(e+1)%10+(1+(e+exitCarry D.reverse 0)/10) := by
      simpa only [hEshape,hVshape,thirteenElevenPhase44Tail,digits,exitCarry,
        List.reverse_cons,exit_append,List.cons_append,List.zipWith_cons_cons,
        List.headD_cons] using hh.symm
    omega
  have hw12 : w≤12 := by simpa only [hWshape,List.headD_cons] using hUpper.2.1
  have hvs : v=3 ∨ v=4 ∨ v=8 := by
    simpa only [hVshape,List.headD_cons] using hVset
  have hRows := late_earlier_head_scalar w (exitCarry T.reverse 1) z
    (exitCarry K.reverse 0) a (exitCarry L.reverse 0) e
    (exitCarry D.reverse 0) v hw12 ht hq hr hs hwr hz ha har rfl hv hvs
  have hWset : w=10 ∨ w=11 ∨ w=12 := by
    rcases hRows.2 with h10 | h110 | h111 | h12
    · exact Or.inl h10.1
    · exact Or.inr (Or.inl h110.1)
    · exact Or.inr (Or.inl h111.1)
    · exact Or.inr (Or.inr h12.1)
  have hZset : z=1 ∨ z=3 ∨ z=5 := by
    rcases hRows.2 with h10 | h110 | h111 | h12
    · exact Or.inl h10.2.1
    · exact Or.inr (Or.inl h110.2.1)
    · exact Or.inr (Or.inl h111.2.1)
    · exact Or.inr (Or.inr h12.2.1)
  have hRset : a=3 ∨ a=5 ∨ a=7 := by
    rcases hRows.2 with h10 | h110 | h111 | h12
    · exact Or.inl h10.2.2.1
    · exact Or.inr (Or.inl h110.2.2.1)
    · exact Or.inr (Or.inl h111.2.2.1)
    · exact Or.inr (Or.inr h12.2.2.1)
  refine ⟨h40,hZword,h42,hEword,h44,hUpper.1,hWne,hZne,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hWshape,List.tail_cons] using hRows.1
  · simpa only [hWshape,hZshape,hRshape,hEshape,hVshape,
      List.headD_cons,List.tail_cons] using hRows.2
  · simpa only [hWshape,List.headD_cons] using hWset
  · simpa only [hZshape,List.headD_cons] using hZset
  · simpa only [hRshape,List.headD_cons] using hRset
  · intro h12
    rcases hf with hf2 | hf11
    · exact hf2
    · have h11 := hUpper.2.2 hf11
      omega

abbrev SixteenLateEarlierActual (Q : Nat → List Nat) : Prop :=
  ∃ (f : Nat) (G W Z R E V : List Nat),
    Q 40=2::14::3::8::f::G ∧
    Q 41=10::7::8::11::10::W ∧ Q 42=1::15::17::3::2::Z ∧
    Q 43=6::7::14::11::5::R ∧ Q 44=12::15::9::3::11::E ∧
    Q 45=8::9::5::13::5::V ∧
    bounded G ∧ bounded W ∧ bounded Z ∧ bounded R ∧ bounded E ∧ bounded V ∧
    R≠[] ∧ V≠[] ∧ exitCarry W.reverse 1=1 ∧
    exitCarry R 0=0 ∧ exitCarry R.reverse 0=0 ∧
    exitCarry V 0=1 ∧ exitCarry V.reverse 1=0 ∧
    (f=2 ∨ f=11) ∧ LateEarlierHeadFacts f G W Z R E V ∧
    (W.headD 0=12 → (Q 39).tail.tail.tail.tail.headD 0=10)

abbrev SixteenElevenLateEarlierTrace (Q : Nat → List Nat) : Prop :=
  SixteenElevenLateOpeningTrace Q ∧ SixteenLateEarlierActual Q

/-- Identical Q43 and Q45 words join the earlier and late suffix witnesses. -/
theorem sixteen_eleven_late_earlier_heads
    (Q : Nat → List Nat) (hLate : SixteenElevenLateOpeningTrace Q) :
    SixteenElevenLateEarlierTrace Q := by
  have hKeep := hLate
  have hBase : SixteenElevenTenFifteenTrace Q := hLate.1
  have hOpening : SixteenElevenThirteenOpeningTrace Q := hBase.1
  have hThirteen : SixteenElevenThirteenTrace Q := hOpening.1
  have hFive : MiddleThirteenElevenFiveTrace Q := hThirteen.2.2.1
  obtain ⟨u,f,A,G,W,Z,R,h39,h40,h41,h42,h43,hAid,hGid,hWid,hZid,hRid,
    hA,hG,hW,hZ,hR,hRne,hGword,hZword,hWr,hUf,h40cut,h42cut⟩ := hBase.2
  obtain ⟨Rf,Ef,Vf,Yf,h42f,h43f,h44f,h45f,hRf,hEf,hVfB,hYf,hRfne,hVfne,
    hEword,hRf0,hRfr0,hVf0,hVfr1,h42fcut,h44fcut,h44short⟩ := hFive
  obtain ⟨V0,C0,J0,E0,S0,h45Late,h46Late,h47Late,h48Late,h49Late,
    hVId,hCId,hJId,hEId,hSId,hVB,hCB,hJB,hEB,hSB,hVne,hCne,hJne,hEne,hSne,
    hVf,hVr,hJf,hJr,hSf,hSr,hS7,hS9,hLateHeads⟩ := hLate.2
  have hRjoin : Rf=R := by
    simpa only [List.cons.injEq] using h43f.symm.trans h43
  subst Rf
  have hVjoin : Vf=V0 := by
    simpa only [List.cons.injEq] using h45f.symm.trans h45Late
  have hVset : Vf.headD 0=3 ∨ Vf.headD 0=4 ∨ Vf.headD 0=8 := by
    simpa only [← hVjoin] using hLateHeads.2.2.2.2.2.2
  have hf : f=2 ∨ f=11 := by
    rcases hUf with h10 | h15
    · exact Or.inl h10.2.2
    · exact Or.inr h15.2.2
  have hRaw := late_earlier_head_sources f G W Z R Ef Vf hf
    hG hW hZ hR hEf hRne hVfne hWr hRfr0
    h40cut hZword h42cut hEword h44short hVset
  have hForced : W.headD 0=12 → (Q 39).tail.tail.tail.tail.headD 0=10 := by
    intro h12
    have hf2 : f=2 := hRaw.2.2.2.2.2.2.2.2.2.2.2.2.2 h12
    have hu10 : u=10 := by
      rcases hUf with h10 | h15
      · exact h10.1
      · have hf11 : f=11 := h15.2.2
        omega
    simpa only [h39,List.tail_cons,List.headD_cons] using hu10
  exact ⟨hKeep,f,G,W,Z,R,Ef,Vf,h40,h41,h42,h43,h44f,h45f,
    hG,hW,hZ,hR,hEf,hVfB,hRne,hVfne,hWr,hRf0,hRfr0,hVf0,hVfr1,hf,hRaw,hForced⟩

theorem returning_phase43_seven_eight_sixteen_eleven_late_earlier_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (((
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
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateEarlierTrace Q) := by
  have hKeep := returning_phase43_seven_eight_sixteen_eleven_late_opening_sources Q h hsix hp hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16 h39
  exact sixteen_eleven_late_earlier_heads Q (hKeep.2 h11 hone h16 h39)

theorem returning_phase12_two_second9_seven_eight_sixteen_eleven_late_earlier_heads
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
    (((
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
      (Q 39).tail.tail.headD 0=11 → SixteenElevenLateEarlierTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_sixteen_eleven_late_opening_sources Q h P hrow12 h9 hk7 h8
  refine ⟨hKeep,?_⟩
  intro h11 hone h16 h39
  exact sixteen_eleven_late_earlier_heads Q (hKeep.2 h11 hone h16 h39)

end PhaseFortyThreeSevenEightSixteenLateEarlierHeads
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateEarlierHeads.eleven_phase40_tail_head_upper
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateEarlierHeads.late_earlier_head_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateEarlierHeads.sixteen_eleven_late_earlier_heads
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateEarlierHeads.returning_phase43_seven_eight_sixteen_eleven_late_earlier_heads
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightSixteenLateEarlierHeads.returning_phase12_two_second9_seven_eight_sixteen_eleven_late_earlier_heads
