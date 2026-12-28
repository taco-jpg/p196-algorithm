import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneSixteenSixtyCoupled
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateRepeated
import Lean.PrivateName

/-! Continue the SAME accepted-t16 word through complete phase56/58/60
maps. The existing accepted phase56 factor and phase58 terminal cut are
reused through pure aliases. Both whole physical parent results remain
literal; no new physical, width or independent-port premise is added. -/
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


open PhaseFortyThreeSevenEightElevenOneSixteenSixtyCoupled

macro "ffba_sixteen_sixty_cut_word" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateRepeated
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateRepeated.cutWord))

macro "ffba_sixteen_sixty_cut_length" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateRepeated
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateRepeated.cutWord_length))

macro "ffba_sixteen_sixty_cut_cons" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateRepeated
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateRepeated.cutWord_cons))

macro "ffba_sixteen_sixty_three_factor" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateRepeated
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateRepeated.phase56_three_factor))

macro "ffba_sixteen_sixty_seventeen_cut" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateRepeated
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateRepeated.phase58_seventeen_cut))

namespace PhaseFortyThreeSevenEightElevenOneSixteenSixtyLater

def SixteenPhase56Rows (d w a : Nat) : Prop :=
  (d=17 ∧ a=11) ∨ (d=18 ∧ a=12) ∨
  (d=9 ∧ w=0 ∧ a=12) ∨ (d=9 ∧ w=1 ∧ a=13)

private theorem sixteen_phase56_scalar (d w a : Nat)
    (hd : d=9 ∨ d=17 ∨ d=18) (hw : w≤1)
    (ha : a=d%10+3+(d+w)/10) :
    SixteenPhase56Rows d w a ∧ (a=11 ∨ a=12 ∨ a=13) := by
  have hwc : w=0 ∨ w=1 := by omega
  rcases hd with rfl | rfl | rfl <;>
    rcases hwc with rfl | rfl <;>
    simp_all [SixteenPhase56Rows]

/-- The already accepted phase56 factor retains the complete terminal16.
Its positive final cut length excludes the empty following word. -/
theorem sixteen_phase56_full_following
    (d : Nat) (X A : List Nat) (hD : bounded (d::X))
    (hmap : phase56Prefix (3::d::X)=(8::A)++[16]) :
    A≠[] ∧ A.length=X.length+1 ∧
    A.headD 0=d%10+3+exitCarry (d::X).reverse 0 ∧
    ffba_sixteen_sixty_cut_word X (d/10) 0 (8+exitCarry X (d/10))
      ((d+exitCarry X.reverse 0)%10)=A.tail++[16] := by
  have hfactor := ffba_sixteen_sixty_three_factor d X hD
  have htail :
      (d%10+3+exitCarry (d::X).reverse 0)::
        ffba_sixteen_sixty_cut_word X (d/10) 0 (8+exitCarry X (d/10))
          ((d+exitCarry X.reverse 0)%10)=A++[16] :=
    (List.cons.inj (hfactor.symm.trans hmap)).2
  have hlen := congrArg (fun L : List Nat => L.length) htail
  simp only [List.length_cons,List.length_append,List.length_nil,
    ffba_sixteen_sixty_cut_length] at hlen
  have hAlen : A.length=X.length+1 := by omega
  have hAne : A≠[] := by
    intro hz
    have hbad := hAlen
    simp only [hz,List.length_nil] at hbad
    omega
  obtain ⟨a,G,hAshape⟩ := List.exists_cons_of_ne_nil hAne
  have hAhead : A.headD 0=d%10+3+exitCarry (d::X).reverse 0 := by
    have hh := congrArg (fun L : List Nat => L.headD 0) htail
    simpa only [hAshape,List.cons_append,List.headD_cons] using hh.symm
  have hcut :
      ffba_sixteen_sixty_cut_word X (d/10) 0 (8+exitCarry X (d/10))
        ((d+exitCarry X.reverse 0)%10)=A.tail++[16] := by
    have hh := congrArg (fun L : List Nat => L.tail) htail
    simpa only [hAshape,List.cons_append,List.tail_cons] using hh
  exact ⟨hAne,hAlen,hAhead,hcut⟩

private theorem sixteen_phase60_small_scalar (a k e t z : Nat)
    (ha : a=11 ∨ a=12 ∨ a=13) (hk : k≤1) (ht : t≤1)
    (he : e=a%10+(a+k)%10)
    (hz : z=(e+8+1)%10+(e+8+t)%10) (hz9 : z≤9) :
    e=2*(a-10)+k ∧ 2≤e ∧ e≤6 ∧ 1≤z ∧
      (a=13 → k=0 ∧ e=6 ∧ t=0 ∧ z=9) := by
  have hkc : k=0 ∨ k=1 := by omega
  have htc : t=0 ∨ t=1 := by omega
  rcases ha with rfl | rfl | rfl <;>
    rcases hkc with rfl | rfl <;>
    rcases htc with rfl | rfl <;>
    simp_all

private theorem sixteen_three_later_heads
    (Q : Nat → List Nat) (hRows : FiftySixSixtyHeadRows Q)
    (h3 : (Q 56).headD 0=3) :
    (Q 57).headD 0=8 ∧ exitCarry (Q 57).tail.reverse 1=1 ∧
    (Q 58).headD 0=17 ∧ (Q 59).headD 0=14 ∧
    exitCarry (Q 59).tail.reverse 1=1 ∧ (Q 60).headD 0=9 ∧
    exitCarry (Q 60).tail.reverse 0=0 := by
  change FiftySixSixtyRows ((Q 56).headD 0)
    (exitCarry (Q 56).tail.reverse 0) ((Q 57).headD 0)
    (exitCarry (Q 57).tail.reverse 1) ((Q 58).headD 0)
    ((Q 59).headD 0) (exitCarry (Q 59).tail.reverse 1)
    ((Q 60).headD 0) (exitCarry (Q 60).tail.reverse 0) at hRows
  rw [h3] at hRows
  rcases hRows with h9 | h1or10 | h3or12
  · have hbad : (3:Nat)=9 := h9.1
    omega
  · rcases h1or10.1 with h1 | h10 <;> omega
  · exact h3or12.2

abbrev SixteenSixtyLaterTrace (Q : Nat → List Nat) : Prop :=
  ∃ (B D A E K Z : List Nat) (d w a k e t : Nat),
    Q 55=11::B ∧ Q 56=3::D ∧ Q 57=8::A ∧ Q 58=17::E ∧
    Q 59=14::(e+8)::K ∧ Q 60=9::Z ∧
    D=N152CarrySeparation.NeutralRunInverse.aligned B 1 0 ∧
    E=N152CarrySeparation.NeutralRunInverse.aligned A 0 1 ∧
    Z=N152CarrySeparation.NeutralRunInverse.aligned ((e+8)::K) 1 1 ∧
    bounded B ∧ bounded D ∧ bounded A ∧ bounded E ∧ bounded K ∧ bounded Z ∧
    D≠[] ∧ A≠[] ∧ E≠[] ∧ Z≠[] ∧ A.length=D.length ∧
    d=D.headD 0 ∧ w=exitCarry D.tail.reverse 0 ∧
    a=A.headD 0 ∧ k=exitCarry A.tail.reverse 1 ∧
    e=E.headD 0 ∧ t=exitCarry K.reverse 1 ∧
    (d=9 ∨ d=17 ∨ d=18) ∧ w≤1 ∧ k≤1 ∧ t≤1 ∧
    SixteenPhase56Rows d w a ∧ e=2*(a-10)+k ∧ 2≤e ∧ e≤6 ∧
    1≤Z.headD 0 ∧ Z.headD 0≤9 ∧
    (a=13 → k=0 ∧ e=6 ∧ t=0 ∧ Z.headD 0=9) ∧
    exitCarry A.reverse 1=1 ∧ exitCarry E.reverse 1=0 ∧
    exitCarry ((e+8)::K).reverse 1=1 ∧ exitCarry Z.reverse 0=0 ∧
    phase56Prefix (3::D)=(8::A)++[16] ∧
    phase58Prefix (17::E)=(14::(e+8)::K)++[10] ∧
    phase60Prefix (9::Z)=5::Q 61 ∧
    ffba_sixteen_sixty_cut_word D.tail (d/10) 0
      (8+exitCarry D.tail (d/10)) ((d+exitCarry D.tail.reverse 0)%10)=
        A.tail++[16] ∧
    ffba_sixteen_sixty_cut_word E.tail ((e+1)/10) 1
      (4+exitCarry E.tail ((e+1)/10)) ((e+exitCarry E.tail.reverse 1)%10)=
        K++[10] ∧
    ffba_sixteen_sixty_cut_word Z 1 0 (2+exitCarry Z 1) 9=Q 61 ∧
    (Q 61).headD 0=(Z.headD 0+1)%10+9 ∧
    ((Q 61).headD 0=9 ∨ (11≤(Q 61).headD 0 ∧ (Q 61).headD 0≤18))

/-- The full universal maps and head rows are kept before projection.
Every later word is the actual continuation of the B in Q55, and the
phase60 zero outlet filters the SAME K appearing in the terminal10 cut. -/
theorem sixteen_sixty_later_sources
    (Q : Nat → List Nat) (hCoupled : SixteenSixtyCoupledTrace Q)
    (hLate : FiftySixSixtyTrace Q) (hHeads : FiftySixSixtyHeadRows Q) :
    SixteenSixtyCoupledTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SixteenSixtyLaterTrace Q := by
  have hKeepCoupled := hCoupled
  have hKeepLate := hLate
  have hKeepHeads := hHeads
  obtain ⟨H,V,B,q,r,c,u,h53,h54,h55,h56,hH,hV,hB,hHne,hVne,hBne,
    hq,hr,hc,hu,hrdef,hcdef,hudef,hVdef,hVr,hBr,hBf,hmap54,hBlen,
    hv,hb,hCoupledRows⟩ := hCoupled
  obtain ⟨hEdges,h56b,h57b,h58b,h59b,h60b,h61b,hMap56,h57f,h57r,
    h58aligned,hMap58,h59f,h59r,h60aligned,hMap60⟩ := hLate
  let D := N152CarrySeparation.NeutralRunInverse.aligned B 1 0
  have h56actual : Q 56=3::D := h56
  have h3 : (Q 56).headD 0=3 := by
    simp only [h56actual,List.headD_cons]
  have hSelected := sixteen_three_later_heads Q hHeads h3
  have hDhead : (Q 56).tail.headD 0=D.headD 0 := by
    simp only [h56actual,List.tail_cons]
  have hdset : D.headD 0=9 ∨ D.headD 0=17 ∨ D.headD 0=18 := by
    rcases hCoupledRows with hzero | hone
    · have hh : D.headD 0=17+u := hDhead.symm.trans hzero.2.2.2.2.2
      omega
    · exact Or.inl (hDhead.symm.trans hone.2.2.2.2)
  have hD : bounded D := by
    intro x hx
    apply h56b x
    rw [h56actual]
    exact List.mem_cons_of_mem 3 hx
  have hDne : D≠[] := by
    intro hz
    have hh := hdset
    simp only [hz,List.headD_nil] at hh
    omega
  obtain ⟨d,X,hDshape⟩ := List.exists_cons_of_ne_nil hDne
  have hd : d=9 ∨ d=17 ∨ d=18 := by
    simpa only [hDshape,List.headD_cons] using hdset
  have hDX : bounded (d::X) := by simpa only [hDshape] using hD
  let w := exitCarry X.reverse 0
  have hw : w≤1 := by
    simpa only [hDshape,List.tail_cons,w] using
      ffba_seven_even_tail_bound D 0 hD (by decide)
  have h57ne : Q 57≠[] := by
    intro hz
    have hh := hSelected.1
    simp only [hz,List.headD_nil] at hh
    omega
  obtain ⟨head57,A,h57shape⟩ := List.exists_cons_of_ne_nil h57ne
  have hhead57 : head57=8 := by
    simpa only [h57shape,List.headD_cons] using hSelected.1
  have h57actual : Q 57=8::A := by
    simpa only [hhead57] using h57shape
  have hA : bounded A := by
    intro x hx
    apply h57b x
    rw [h57actual]
    exact List.mem_cons_of_mem 8 hx
  have hAr : exitCarry A.reverse 1=1 := by
    simpa only [h57actual,List.tail_cons] using hSelected.2.1
  have hmap56 : phase56Prefix (3::D)=(8::A)++[16] := by
    simpa only [h56actual,h57actual] using hMap56
  have hmap56cons : phase56Prefix (3::d::X)=(8::A)++[16] := by
    simpa only [hDshape] using hmap56
  obtain ⟨hAne,hAlen,hAhead,hcut56⟩ :=
    sixteen_phase56_full_following d X A hDX hmap56cons
  obtain ⟨a,G,hAshape⟩ := List.exists_cons_of_ne_nil hAne
  have haexpr : a=d%10+3+(d+w)/10 := by
    simpa only [hAshape,List.headD_cons,List.reverse_cons,
      exit_append,exitCarry,w] using hAhead
  obtain ⟨hRows56,ha⟩ := sixteen_phase56_scalar d w a hd hw haexpr
  let k := exitCarry G.reverse 1
  have hk : k≤1 := by
    simpa only [hAshape,List.tail_cons,k] using
      ffba_seven_even_tail_bound A 1 hA (by decide)
  have hadiv : a/10=1 := by rcases ha with h11 | h12 | h13 <;> omega
  let E := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
  let e := a%10+(a+k)%10
  let W := N152CarrySeparation.NeutralRunInverse.aligned G 1 1
  have hEword : E=e::W := by
    simp only [E,hAshape,aligned_cons,Nat.add_zero,hadiv,k,e,W]
  have hEne : E≠[] := by
    intro hz
    have hbad := hEword.symm.trans hz
    cases hbad
  have hePre : 2≤e ∧ e≤7 := by
    dsimp only [e]
    rcases ha with h11 | h12 | h13 <;> omega
  have h58actual : Q 58=17::E := by
    simpa only [h57actual,aligned_cons,hAr,Nat.add_zero,
      Nat.reduceMod,Nat.reduceAdd,Nat.reduceDiv,E] using h58aligned
  have hE : bounded E := by
    intro x hx
    apply h58b x
    rw [h58actual]
    exact List.mem_cons_of_mem 17 hx
  have hEr : exitCarry E.reverse 1=0 := by
    have ht := ffba_seven_even_tail_bound E 1 hE (by decide)
    have hrev := ffba_seven_even_reverse_head E 1 hEne
    have hh : E.headD 0=e := by simp only [hEword,List.headD_cons]
    rw [hrev,hh]
    omega
  have hEW : bounded (e::W) := by simpa only [hEword] using hE
  have hmap58cons : phase58Prefix (17::e::W)=Q 59++[10] := by
    simpa only [h58actual,hEword] using hMap58
  obtain ⟨K,h59word,hK,hcut58,hquot59⟩ :=
    ffba_sixteen_sixty_seventeen_cut e W (Q 59) hEW h59b
      hmap58cons hSelected.2.2.2.2.1
  have hErcons : exitCarry (e::W).reverse 1=0 := by
    simpa only [hEword] using hEr
  have h59cell : (e+1)%10+7+exitCarry (e::W).reverse 1=e+8 := by
    rw [hErcons]
    omega
  have h59actual : Q 59=14::(e+8)::K := by
    simpa only [h59cell] using h59word
  have hCr : exitCarry ((e+8)::K).reverse 1=1 := by
    simpa only [h59actual,List.tail_cons] using hSelected.2.2.2.2.1
  let t := exitCarry K.reverse 1
  have ht : t≤1 := exit_bound K.reverse 1 (by decide)
    (fun x hx => hK x (List.mem_reverse.mp hx))
  let Z := N152CarrySeparation.NeutralRunInverse.aligned ((e+8)::K) 1 1
  have h60actual : Q 60=9::Z := by
    simpa only [h59actual,aligned_cons,hCr,Nat.add_zero,
      Nat.reduceMod,Nat.reduceAdd,Nat.reduceDiv,Z] using h60aligned
  have hZ : bounded Z := by
    intro x hx
    apply h60b x
    rw [h60actual]
    exact List.mem_cons_of_mem 9 hx
  have hZword :
      Z=((e+8+1)%10+(e+8+t)%10)::
        N152CarrySeparation.NeutralRunInverse.aligned K ((e+8+1)/10) 1 := by
    simp only [Z,aligned_cons,t]
  have hZne : Z≠[] := by
    intro hz
    have hbad := hZword.symm.trans hz
    cases hbad
  have hZhead : Z.headD 0=(e+8+1)%10+(e+8+t)%10 := by
    simp only [hZword,List.headD_cons]
  have hZr : exitCarry Z.reverse 0=0 := by
    simpa only [h60actual,List.tail_cons] using hSelected.2.2.2.2.2.2
  have hZ9 : Z.headD 0≤9 := by
    have hzero : (Z.headD 0+exitCarry Z.tail.reverse 0)/10=0 :=
      (ffba_seven_even_reverse_head Z 0 hZne).symm.trans hZr
    omega
  have hsmall := sixteen_phase60_small_scalar a k e t (Z.headD 0)
    ha hk ht rfl hZhead hZ9
  have hwhole60 : exitCarry (9::Z).reverse 0=0 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hZr,
      Nat.reduceAdd,Nat.reduceDiv]
  have hmap60 : phase60Prefix (9::Z)=5::Q 61 := by
    simpa only [h60actual] using hMap60
  have hfactor60 := hmap60
  change ffba_sixteen_sixty_cut_word (9::Z) 1 0
    (2+exitCarry (9::Z) 1) (5+exitCarry (9::Z).reverse 0)=5::Q 61 at hfactor60
  rw [hwhole60,ffba_sixteen_sixty_cut_cons] at hfactor60
  simp only [hZr,exitCarry,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hfactor60
  have hcut60 : ffba_sixteen_sixty_cut_word Z 1 0 (2+exitCarry Z 1) 9=Q 61 :=
    (List.cons.inj hfactor60).2
  have h61head : (Q 61).headD 0=(Z.headD 0+1)%10+9 := by
    obtain ⟨z,L,hZshape⟩ := List.exists_cons_of_ne_nil hZne
    have hh := congrArg (fun T : List Nat => T.headD 0) hcut60.symm
    simpa only [hZshape,ffba_sixteen_sixty_cut_cons,List.headD_cons] using hh
  have h61range :
      (Q 61).headD 0=9 ∨ (11≤(Q 61).headD 0 ∧ (Q 61).headD 0≤18) := by
    have hZlo : 1≤Z.headD 0 := hsmall.2.2.2.1
    by_cases hz : Z.headD 0=9
    · left
      rw [hz] at h61head
      simpa only [Nat.reduceAdd,Nat.reduceMod] using h61head
    · right
      have hupper : Z.headD 0≤8 := by omega
      have hm : (Z.headD 0+1)%10=Z.headD 0+1 := by omega
      rw [hm] at h61head
      omega
  have hAlenD : A.length=D.length := by
    simpa only [hDshape,List.length_cons] using hAlen
  have hmap58 :
      phase58Prefix (17::E)=(14::(e+8)::K)++[10] := by
    simpa only [h58actual,h59actual] using hMap58
  have hcut56actual :
      ffba_sixteen_sixty_cut_word D.tail (d/10) 0
        (8+exitCarry D.tail (d/10)) ((d+exitCarry D.tail.reverse 0)%10)=
          A.tail++[16] := by
    simpa only [hDshape,List.tail_cons] using hcut56
  have hcut58actual :
      ffba_sixteen_sixty_cut_word E.tail ((e+1)/10) 1
        (4+exitCarry E.tail ((e+1)/10)) ((e+exitCarry E.tail.reverse 1)%10)=
          K++[10] := by
    simpa only [hEword,List.tail_cons] using hcut58
  refine ⟨hKeepCoupled,hKeepLate,hKeepHeads,
    B,D,A,E,K,Z,d,w,a,k,e,t,h55,h56actual,h57actual,h58actual,h59actual,
    h60actual,rfl,rfl,rfl,hB,hD,hA,hE,hK,hZ,hDne,hAne,hEne,hZne,hAlenD,
    ?_,?_,?_,?_,?_,rfl,hd,hw,hk,ht,hRows56,hsmall.1,hsmall.2.1,hsmall.2.2.1,
    hsmall.2.2.2.1,hZ9,hsmall.2.2.2.2,hAr,hEr,hCr,hZr,
    hmap56,hmap58,hmap60,hcut56actual,hcut58actual,hcut60,h61head,h61range⟩
  · simp only [hDshape,List.headD_cons]
  · simp only [hDshape,List.tail_cons,w]
  · simp only [hAshape,List.headD_cons]
  · simp only [hAshape,List.tail_cons,k]
  · simp only [hEword,List.headD_cons]

/-- Preserve the entire previous physical return before the new complete late maps. -/
theorem returning_phase43_seven_eight_eleven_one_sixteen_sixty_later
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (  (  (((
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
        SixteenSixtyCoupledTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      SixteenSixtyCoupledTrace Q ∧ FiftySixSixtyTrace Q ∧
        FiftySixSixtyHeadRows Q ∧ SixteenSixtyLaterTrace Q) := by
  have hKeep := returning_phase43_seven_eight_eleven_one_sixteen_sixty Q h hsix hp hk7 h8
  have hLate := returning_phase56_sixty_head_rows Q h
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  exact sixteen_sixty_later_sources Q (hKeep.2 h11 hone h16).2.2
    hLate.2.2.2.2.1 hLate.2.2.2.2.2


/-- Preserve the entire previous physical return before the new complete late maps. -/
theorem returning_phase12_two_second9_seven_eight_eleven_one_sixteen_sixty_later
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h8 : (Q 49).tail.headD 0=8) :
  (  (  (((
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
        SixteenSixtyCoupledTrace Q)) ∧
    ((Q 49).tail.tail.headD 0=11 →
      exitCarry (Q 49).tail.tail.tail.reverse 0=1 →
      (Q 49).tail.tail.tail.headD 0=16 →
      SixteenSixtyCoupledTrace Q ∧ FiftySixSixtyTrace Q ∧
        FiftySixSixtyHeadRows Q ∧ SixteenSixtyLaterTrace Q) := by
  have hKeep := returning_phase12_two_second9_seven_eight_eleven_one_sixteen_sixty Q h P hrow12 h9 hk7 h8
  have hLate := returning_phase56_sixty_head_rows Q h
  refine ⟨hKeep,?_⟩
  intro h11 hone h16
  exact sixteen_sixty_later_sources Q (hKeep.2 h11 hone h16).2.2
    hLate.2.2.2.2.1 hLate.2.2.2.2.2

#print axioms sixteen_phase56_full_following
#print axioms sixteen_sixty_later_sources
#print axioms returning_phase43_seven_eight_eleven_one_sixteen_sixty_later
#print axioms returning_phase12_two_second9_seven_eight_eleven_one_sixteen_sixty_later
end PhaseFortyThreeSevenEightElevenOneSixteenSixtyLater
end UniformCapLeftTailDynamics
