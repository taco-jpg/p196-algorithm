import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateEleven
import Lean.PrivateName

/-! Generic head13 through the same complete phase54/56/58 words.
The following-head bound is explicit; no second6 or second8 physical
source for that bound is assumed. This source is uncompiled. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenLaterSources PhaseFortyThreeSevenSevenEarlier
open PhaseFortyThreeSevenSevenOpeningRows PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenSixRefined PhaseFortyThreeSevenSixReverseZero
open PhaseFortyThreeSevenSevenSameJ PhaseFortyThreeSevenSevenSixtySources
open PhaseFortyThreeSevenSevenSixtyRefined PhaseFortyThreeSevenSixZeroLeading
open PhaseFortyThreeSevenSixZeroLateHeads PhaseFortyThreeSevenSixZeroLateRepeated
open PhaseFortyThreeSevenSixZeroLateEleven
open PhaseFortyThreeThreeLater PhaseFortyThreeThreeSameJ
open PhaseFortyThreeThreeFiveFollowing PhaseFortyThreeThreeSixtySources
open PhaseFortyThreeSevenPhaseFortyTwoLower PhaseTwelveTwoSecondNineContinuation
open PhaseFortyThreeTwoFiftyFive PhaseFortyThreeTwoSixty
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

macro "ffba_six_thirteen_reverse_lower" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenSixZeroLateRepeated
    `UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateRepeated.lower_from_reverse))

namespace PhaseFortyThreeSevenSixZeroLateThirteen

private theorem thirteen_alignment_scalar (z : Nat) (hz : z≤1) :
    13%10+(13+z)%10=6+z ∧ ((6+z=6) ∨ (6+z=7)) ∧
      (6+z)+2=8+z ∧ (8+z+1)/10=(9+z)/10 := by
  exact ⟨by omega,by omega,by omega,by omega⟩

private theorem thirteen_chain_scalar (z p e k q : Nat)
    (hz : z≤1) (hp : p≤1) (he : e≤1)
    (hk : k=(8+z+1)%10+(8+z+p)%10)
    (hq : q=k%10+3+(k+e)/10) (hlo : 9≤q) :
    (z=0 ∧ k=17+p ∧ q=11+p) ∨
      (z=1 ∧ p=0 ∧ k=9 ∧ q=12+e) := by
  by_cases hz0 : z=0
  · exact Or.inl ⟨hz0,by omega,by omega⟩
  · have hz1 : z=1 := by omega
    have hp0 : p=0 := by omega
    exact Or.inr ⟨hz1,hp0,by omega,by omega⟩

private theorem thirteen_residual_scalar (z r : Nat) (hz : z≤1) (hr : r≤1) :
    (6+z+1)/10=0 ∧ (6+z+r)%10=6+z+r := by
  exact ⟨by omega,by omega⟩

private theorem thirteen_following_scalar (a z p w s c d r : Nat)
    (ha : a≤18) (hz : z≤1) (hw : w≤1) (hs : s≤1) (hr : r≤1)
    (haq : (a+w)/10=z)
    (hc : c=(a+1)%10+(a+w)%10)
    (hd : d=c%10+(6+z)+(c+s)/10)
    (hdq : (d+r)/10=p) (hhigh : z=1 → p=0) :
    (z=0 ∧ a≤9) ∨ (z=1 ∧ (a=9 ∨ a=10 ∨ a=14 ∨ a=15)) := by
  by_cases hz0 : z=0
  · exact Or.inl ⟨hz0,by omega⟩
  · have hz1 : z=1 := by omega
    have hp0 : p=0 := hhigh hz1
    refine Or.inr ⟨hz1,?_⟩
    by_cases h9 : a=9
    · exact Or.inl h9
    by_cases h10 : a=10
    · exact Or.inr (Or.inl h10)
    by_cases h14 : a=14
    · exact Or.inr (Or.inr (Or.inl h14))
    have haCases : a=11 ∨ a=12 ∨ a=13 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by
      omega
    have h15 : a=15 := by
      rcases haCases with h | h | h | h | h | h | h <;>
        subst a <;>
        rcases (show w=0 ∨ w=1 by omega) with hw0 | hw1 <;>
        subst w <;>
        simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hc haq <;>
        subst c <;>
        rcases (show s=0 ∨ s=1 by omega) with hs0 | hs1 <;>
        subst s <;>
        simp only [hz1,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hd <;>
        omega
    exact Or.inr (Or.inr (Or.inr h15))

private theorem thirteen_following_bound_scalar (a : Nat)
    (h : a≤9 ∨ a=9 ∨ a=10 ∨ a=14 ∨ a=15) (h13 : a≤13) : a≤10 := by
  rcases h with hlo | h9 | h10 | h14 | h15 <;> omega

/-- This6/7 factor retains its whole high0 residual and final pad. -/
private theorem phase54_six_seven_factor (v : Nat) (C : List Nat)
    (hv : v=6 ∨ v=7) (hC : bounded C) :
    phase54Prefix (11::v::C)=11::(v+2)::phase54ElevenFollowingResidual v C := by
  have hv7 : v≤7 := by rcases hv with hv | hv <;> omega
  have hr : exitCarry C.reverse 0≤1 := exit_bound C.reverse 0 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hvr : exitCarry (v::C).reverse 0=0 := by
    rw [List.reverse_cons,exit_append]
    change (v+exitCarry C.reverse 0)/10=0
    omega
  have hwhole : exitCarry (11::v::C).reverse 0=1 := by
    rw [List.reverse_cons,exit_append]
    change (11+exitCarry (v::C).reverse 0)/10=1
    simp only [hvr,Nat.reduceAdd,Nat.reduceDiv]
  have hmod : (v+1)%10=v+1 := by omega
  unfold phase54Prefix phase54ElevenFollowingResidual
  rw [hwhole,ffba_seven_six_zero_reverse_digits_cons 11 (v::C) 0,
    ffba_seven_six_zero_reverse_digits_cons v C 0]
  simp only [digits,exitCarry,hvr,hmod,List.cons_append,
    List.zipWith_cons_cons,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
    Nat.add_assoc,Nat.add_zero]

/-- Singleton13 produces an actual final17, not the supplied terminal16. -/
private theorem thirteen_nil_impossible (V B Z : List Nat)
    (hV : V=aligned [13] 0 1)
    (h54 : phase54Prefix (11::V)=11::B)
    (h56 : phase56Prefix (3::aligned B 1 0)=Z++[16]) : False := by
  have hVseven : V=[7] := hV
  have h54n := h54
  rw [hVseven] at h54n
  change [11,9,9]=11::B at h54n
  have hBnine : B=[9,9] := (List.cons.inj h54n).2.symm
  have h56n := h56
  rw [hBnine] at h56n
  change [8,12,18,17]=Z++[16] at h56n
  have hh := congrArg (fun W : List Nat => W.reverse.headD 0) h56n
  have hbad : (17 : Nat)=16 := by
    simpa only [List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,List.reverse_append,List.headD_cons] using hh
  exact (by decide : (17 : Nat)≠16) hbad

def ThirteenPhase56Rows (z p e k q a : Nat) : Prop :=
  (z=0 ∧ k=17+p ∧ q=11+p ∧ a≤9) ∨
    (z=1 ∧ p=0 ∧ k=9 ∧ q=12+e ∧ (a=9 ∨ a=10 ∨ a=14 ∨ a=15))

def ThirteenFollowingSources (T V B Z : List Nat) : Prop :=
  V=aligned T 0 1 ∧ phase54Prefix (11::V)=11::B ∧
  phase56Prefix (3::aligned B 1 0)=Z++[16] ∧
  ∃ (A C D X H : List Nat) (z p e k q : Nat),
    T=13::A ∧ V=(6+z)::C ∧ B=(8+z)::D ∧
    C=aligned A 1 1 ∧ D=phase54ElevenFollowingResidual (6+z) C ∧
    X=aligned D ((9+z)/10) 0 ∧
    bounded A ∧ bounded C ∧ bounded D ∧ bounded X ∧ bounded H ∧ A≠[] ∧
    z=exitCarry A.reverse 1 ∧ p=exitCarry D.reverse 0 ∧ e=exitCarry X.reverse 0 ∧
    z≤1 ∧ p≤1 ∧ e≤1 ∧
    aligned B 1 0=k::X ∧ Z=8::q::H ∧
    List.zipWith (·+·) (digits X (k/10)++[8+exitCarry X (k/10)])
      (((k+e)%10)::(digits X.reverse 0).reverse)=H++[16] ∧
    ThirteenPhase56Rows z p e k q (A.headD 0)

/-- All carries belong to the same retained words. In the z1 arm,
the actual inlet of X is1; it is not replaced by0. -/
theorem phase54_fiftysix_head_thirteen_sources
    (T V B Z : List Nat)
    (hT : bounded T) (hV : bounded V) (hB : bounded B)
    (hI : bounded (aligned B 1 0)) (hZ : bounded Z)
    (hHead : T.headD 0=13) (hVdef : V=aligned T 0 1)
    (h54 : phase54Prefix (11::V)=11::B)
    (h56 : phase56Prefix (3::aligned B 1 0)=Z++[16])
    (hZr : exitCarry Z.tail.reverse 1=1) :
    ThirteenFollowingSources T V B Z := by
  have hTne : T≠[] := by
    intro hn
    have hbad : (0 : Nat)=13 := by simpa only [hn,List.headD_nil] using hHead
    exact (by decide : (0 : Nat)≠13) hbad
  obtain ⟨n,A,hTword0⟩ := List.exists_cons_of_ne_nil hTne
  have hn : n=13 := by simpa only [hTword0,List.headD_cons] using hHead
  have hTword : T=13::A := by simpa only [hn] using hTword0
  have hA : bounded A := by
    intro x hx
    apply hT x
    rw [hTword]
    exact List.mem_cons_of_mem 13 hx
  have hAne : A≠[] := by
    intro hnA
    have hvn : V=aligned [13] 0 1 := by simpa only [hTword,hnA] using hVdef
    exact thirteen_nil_impossible V B Z hvn h54 h56
  let z := exitCarry A.reverse 1
  let v := 6+z
  let C := aligned A 1 1
  have hz : z≤1 := exit_bound A.reverse 1 (by decide)
    (fun x hx => hA x (List.mem_reverse.mp hx))
  have halign := thirteen_alignment_scalar z hz
  have hVword : V=(6+z)::C := by
    have hstep := aligned_cons 13 A 0 1
    change aligned (13::A) 0 1=(13%10+(13+z)%10)::C at hstep
    have hh := hVdef.trans (show aligned T 0 1=aligned (13::A) 0 1 by rw [hTword])
    exact hh.trans (by simpa only [halign.1] using hstep)
  have hC : bounded C := by
    intro x hx
    apply hV x
    rw [hVword]
    exact List.mem_cons_of_mem (6+z) hx
  let D := phase54ElevenFollowingResidual (6+z) C
  have hBword : B=(8+z)::D := by
    have hm : phase54Prefix (11::(6+z)::C)=11::B := by
      simpa only [hVword] using h54
    have hh := (phase54_six_seven_factor (6+z) C halign.2.1 hC).symm.trans hm
    simpa only [halign.2.2.1,D] using (List.cons.inj hh).2.symm
  have hD : bounded D := by
    intro x hx
    apply hB x
    rw [hBword]
    exact List.mem_cons_of_mem (8+z) hx
  let p := exitCarry D.reverse 0
  let k := (8+z+1)%10+(8+z+p)%10
  let X := aligned D ((9+z)/10) 0
  have hp : p≤1 := exit_bound D.reverse 0 (by decide)
    (fun x hx => hD x (List.mem_reverse.mp hx))
  have hIword : aligned B 1 0=k::X := by
    rw [hBword]
    have hstep := aligned_cons (8+z) D 1 0
    change aligned ((8+z)::D) 1 0=k::aligned D ((8+z+1)/10) 0 at hstep
    simpa only [halign.2.2.2,X] using hstep
  have hK : bounded (k::X) := by simpa only [hIword] using hI
  have hX : bounded X := fun x hx => hK x (List.mem_cons_of_mem k hx)
  let e := exitCarry X.reverse 0
  let q := k%10+3+(k+e)/10
  have he : e≤1 := exit_bound X.reverse 0 (by decide)
    (fun x hx => hX x (List.mem_reverse.mp hx))
  have hkr : exitCarry (k::X).reverse 0=(k+e)/10 := by
    rw [List.reverse_cons,exit_append]
    rfl
  let P := List.zipWith (·+·) (digits X (k/10)++[8+exitCarry X (k/10)])
    (((k+e)%10)::(digits X.reverse 0).reverse)
  have hfactor : phase56Prefix (3::k::X)=8::q::P := by
    have hh := ffba_six_eleven_phase56_factor k X hK
    change phase56Prefix (3::k::X)=
      8::(k%10+3+exitCarry (k::X).reverse 0)::
        List.zipWith (·+·) (digits X (k/10)++[8+exitCarry X (k/10)])
          (((k+exitCarry X.reverse 0)%10)::(digits X.reverse 0).reverse) at hh
    simpa only [hkr,q,P,e] using hh
  have hPpos : 1≤P.length := by
    have hh := ffba_six_eleven_cut_length X (k/10) 0
      (8+exitCarry X (k/10)) ((k+e)%10)
    change P.length=X.length+1 at hh
    rw [hh]
    exact Nat.succ_le_succ (Nat.zero_le _)
  have hm56 : phase56Prefix (3::k::X)=Z++[16] := by simpa only [hIword] using h56
  obtain ⟨H,hZword,hcut⟩ := ffba_six_late_repeated_peel_two 8 q 16 P Z hPpos
    (hfactor.symm.trans hm56)
  have hH : bounded H := by
    intro x hx
    apply hZ x
    rw [hZword]
    exact List.mem_cons_of_mem 8 (List.mem_cons_of_mem q hx)
  have hh : exitCarry H.reverse 1≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hqport : (q+exitCarry H.reverse 1)/10=1 := by
    simpa only [hZword,List.tail_cons,List.reverse_cons,exit_append,exitCarry] using hZr
  have hqlo := ffba_six_thirteen_reverse_lower q (exitCarry H.reverse 1) hh hqport
  have hchain := thirteen_chain_scalar z p e k q hz hp he rfl rfl hqlo
  have hhigh : z=1 → p=0 := by
    intro hz1
    rcases hchain with hzero | hone
    · exact False.elim ((by decide : (0 : Nat)≠1) (hzero.1.symm.trans hz1))
    · exact hone.2.1
  obtain ⟨a,A0,hAword⟩ := List.exists_cons_of_ne_nil hAne
  have ha18 : a≤18 := by
    apply hA a
    rw [hAword]
    exact List.mem_cons_self
  have hA0 : bounded A0 := by
    intro x hx
    apply hA x
    rw [hAword]
    exact List.mem_cons_of_mem a hx
  let w := exitCarry A0.reverse 1
  let c := (a+1)%10+(a+w)%10
  let N := aligned A0 ((a+1)/10) 1
  have hw : w≤1 := exit_bound A0.reverse 1 (by decide)
    (fun x hx => hA0 x (List.mem_reverse.mp hx))
  have haq : (a+w)/10=z := by
    have haexit : exitCarry A.reverse 1=z := rfl
    simpa only [hAword,List.reverse_cons,exit_append,exitCarry,w] using haexit
  have hCword : C=c::N := by
    change aligned A 1 1=c::N
    rw [hAword]
    exact aligned_cons a A0 1 1
  have hN : bounded N := by
    intro x hx
    apply hC x
    rw [hCword]
    exact List.mem_cons_of_mem c hx
  let s := exitCarry N.reverse 0
  let d := c%10+(6+z)+(c+s)/10
  let D0 := List.zipWith (·+·) (digits N (c/10)++[2+exitCarry N (c/10)])
    (((c+s)%10)::(digits N.reverse 0).reverse)
  have hs : s≤1 := exit_bound N.reverse 0 (by decide)
    (fun x hx => hN x (List.mem_reverse.mp hx))
  have hCr : exitCarry C.reverse 0≤1 := exit_bound C.reverse 0 (by decide)
    (fun x hx => hC x (List.mem_reverse.mp hx))
  have hCq : exitCarry C.reverse 0=(c+s)/10 := by
    rw [hCword,List.reverse_cons,exit_append]
    rfl
  have hresidual := thirteen_residual_scalar z (exitCarry C.reverse 0) hz hCr
  have hDword : D=d::D0 := by
    dsimp only [D]
    unfold phase54ElevenFollowingResidual
    simp only [hresidual.1,hresidual.2]
    rw [hCq,hCword,ffba_seven_six_zero_reverse_digits_cons c N 0]
    simp only [digits,exitCarry,List.cons_append,List.zipWith_cons_cons,
      Nat.add_zero,Nat.add_assoc,d,D0,s]
  have hD0 : bounded D0 := by
    intro x hx
    apply hD x
    rw [hDword]
    exact List.mem_cons_of_mem d hx
  have hpp : exitCarry D0.reverse 0≤1 := exit_bound D0.reverse 0 (by decide)
    (fun x hx => hD0 x (List.mem_reverse.mp hx))
  have hdq : (d+exitCarry D0.reverse 0)/10=p := by
    have hdexit : exitCarry D.reverse 0=p := rfl
    simpa only [hDword,List.reverse_cons,exit_append,exitCarry] using hdexit
  have hfollow := thirteen_following_scalar a z p w s c d (exitCarry D0.reverse 0)
    ha18 hz hw hs hpp haq rfl rfl hdq hhigh
  have hAheadRows : (z=0 ∧ A.headD 0≤9) ∨
      (z=1 ∧ (A.headD 0=9 ∨ A.headD 0=10 ∨ A.headD 0=14 ∨ A.headD 0=15)) := by
    simpa only [hAword,List.headD_cons] using hfollow
  have hRows : ThirteenPhase56Rows z p e k q (A.headD 0) := by
    rcases hchain with hlo | hhi
    · rcases hAheadRows with ha0 | ha1
      · exact Or.inl ⟨hlo.1,hlo.2.1,hlo.2.2,ha0.2⟩
      · exact False.elim ((by decide : (0 : Nat)≠1) (hlo.1.symm.trans ha1.1))
    · rcases hAheadRows with ha0 | ha1
      · exact False.elim ((by decide : (0 : Nat)≠1) (ha0.1.symm.trans hhi.1))
      · exact Or.inr ⟨hhi.1,hhi.2.1,hhi.2.2.1,hhi.2.2.2,ha1.2⟩
  exact ⟨hVdef,h54,h56,A,C,D,X,H,z,p,e,k,q,hTword,hVword,hBword,rfl,rfl,rfl,
    hA,hC,hD,hX,hH,hAne,rfl,rfl,rfl,hz,hp,he,hIword,hZword,hcut,hRows⟩

/-- The bound concerns the same literal following suffix. It can be
supplied by a full earlier map, without selecting a new suffix. -/
theorem thirteen_following_of_bound (T V B Z : List Nat)
    (hSources : ThirteenFollowingSources T V B Z)
    (hTail13 : T.tail.headD 0≤13) :
    ThirteenFollowingSources T V B Z ∧ T.tail≠[] ∧ T.tail.headD 0≤10 := by
  have hKeep := hSources
  obtain ⟨hVdef,h54,h56,A,C,D,X,H,z,p,e,k,q,hTword,hVword,hBword,
    hCdef,hDdef,hXdef,hA,hC,hD,hX,hH,hAne,hzdef,hpdef,hedef,hz,hp,he,
    hIword,hZword,hcut,hRows⟩ := hSources
  have ha13 : A.headD 0≤13 := by simpa only [hTword,List.tail_cons] using hTail13
  have hCases : A.headD 0≤9 ∨ A.headD 0=9 ∨ A.headD 0=10 ∨
      A.headD 0=14 ∨ A.headD 0=15 := by
    rcases hRows with hlo | hhi
    · exact Or.inl hlo.2.2.2
    · exact Or.inr hhi.2.2.2.2
  have ha10 := thirteen_following_bound_scalar (A.headD 0) hCases ha13
  exact ⟨hKeep,by simpa only [hTword,List.tail_cons] using hAne,
    by simpa only [hTword,List.tail_cons] using ha10⟩

theorem phase54_fiftysix_head_thirteen_following
    (T V B Z : List Nat)
    (hT : bounded T) (hV : bounded V) (hB : bounded B)
    (hI : bounded (aligned B 1 0)) (hZ : bounded Z)
    (hHead : T.headD 0=13) (hVdef : V=aligned T 0 1)
    (h54 : phase54Prefix (11::V)=11::B)
    (h56 : phase56Prefix (3::aligned B 1 0)=Z++[16])
    (hZr : exitCarry Z.tail.reverse 1=1)
    (hTail13 : T.tail.headD 0≤13) :
    ThirteenFollowingSources T V B Z ∧ T.tail≠[] ∧ T.tail.headD 0≤10 := by
  exact thirteen_following_of_bound T V B Z
    (phase54_fiftysix_head_thirteen_sources T V B Z hT hV hB hI hZ
      hHead hVdef h54 h56 hZr) hTail13

private theorem thirteen_q_bounds (z p e k q a : Nat)
    (hp : p≤1) (he : e≤1) (hRows : ThirteenPhase56Rows z p e k q a) :
    11≤q ∧ q≤13 := by
  rcases hRows with hlo | hhi <;> omega

private theorem thirteen_next_alignment_scalar (q h : Nat)
    (hlo : 11≤q) (hhi : q≤13) (hh : h≤1) :
    q/10=1 ∧ q%10+(q+h)%10≤7 := by
  exact ⟨by omega,by omega⟩

private theorem thirteen_small_next_scalar (w r : Nat)
    (hw : w≤7) (hr : r≤1) :
    (w+r)/10=0 ∧ (w+1)/10=0 ∧
      (w+1)%10+7=8+w ∧ (w+r)%10=w+r := by
  exact ⟨by omega,by omega,by omega,by omega⟩

def ThirteenPhase58Rows (z p e h w s : Nat) : Prop :=
  (z=0 ∧ w=2+2*p+h ∧ s=10+2*p+h) ∨
    (z=1 ∧ p=0 ∧ w=4+2*e+h ∧ s=12+2*e+h)

private theorem thirteen_later_scalar (z p e k q a h w s : Nat)
    (hp : p≤1) (he : e≤1) (hh : h≤1)
    (hRows : ThirteenPhase56Rows z p e k q a)
    (hw : w=q%10+(q+h)%10) (hs : s=8+w) :
    ThirteenPhase58Rows z p e h w s := by
  rcases hRows with hlo | hhi
  · exact Or.inl ⟨hlo.1,by omega,by omega⟩
  · exact Or.inr ⟨hhi.1,hhi.2.1,by omega,by omega⟩

def ThirteenFiftyEightSources (T V B Z W R : List Nat) : Prop :=
  ThirteenFollowingSources T V B Z ∧ W=aligned Z 0 1 ∧
  phase58Prefix W=R++[10] ∧ exitCarry R.tail.reverse 1=1 ∧
  ∃ (A D X H E K : List Nat) (z p e k q h w s : Nat),
    T=13::A ∧ B=(8+z)::D ∧ X=aligned D ((9+z)/10) 0 ∧
    z=exitCarry A.reverse 1 ∧ p=exitCarry D.reverse 0 ∧ e=exitCarry X.reverse 0 ∧
    Z=8::q::H ∧ E=aligned H 1 1 ∧ h=exitCarry H.reverse 1 ∧
    W=17::w::E ∧ R=14::s::K ∧ bounded E ∧ bounded K ∧
    z≤1 ∧ p≤1 ∧ e≤1 ∧ h≤1 ∧ w≤7 ∧
    ThirteenPhase56Rows z p e k q (A.headD 0) ∧
    ThirteenPhase58Rows z p e h w s ∧
    List.zipWith (·+·) (digits E 0++[4+exitCarry E 0])
      ((w+exitCarry E.reverse 1)::(digits E.reverse 1).reverse)=K++[10]

theorem phase54_fiftyeight_head_thirteen_sources
    (T V B Z W R : List Nat)
    (hSources : ThirteenFollowingSources T V B Z)
    (hZr : exitCarry Z.tail.reverse 1=1)
    (hW : bounded W) (hR : bounded R) (hWdef : W=aligned Z 0 1)
    (h58 : phase58Prefix W=R++[10])
    (hRport : exitCarry R.tail.reverse 1=1) :
    ThirteenFiftyEightSources T V B Z W R := by
  have hKeep := hSources
  obtain ⟨hVdef,h54,h56,A,C,D,X,H,z,p,e,k,q,hTword,hVword,hBword,
    hCdef,hDdef,hXdef,hA,hC,hD,hX,hH,hAne,hzdef,hpdef,hedef,hz,hp,he,
    hIword,hZword,hcut,hRows⟩ := hSources
  have hqBounds := thirteen_q_bounds z p e k q (A.headD 0) hp he hRows
  let h := exitCarry H.reverse 1
  let E := aligned H 1 1
  let w := q%10+(q+h)%10
  let s := 8+w
  have hh : h≤1 := exit_bound H.reverse 1 (by decide)
    (fun x hx => hH x (List.mem_reverse.mp hx))
  have hqScalar := thirteen_next_alignment_scalar q h hqBounds.1 hqBounds.2 hh
  have hw : w≤7 := hqScalar.2
  have hZtail : exitCarry (q::H).reverse 1=1 := by
    simpa only [hZword,List.tail_cons] using hZr
  have hWouter : W=17::aligned (q::H) 0 1 := by
    simpa only [hZword,aligned_cons,hZtail,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod] using hWdef
  have hInner : aligned (q::H) 0 1=w::E := by
    simpa only [aligned_cons,Nat.add_zero,hqScalar.1,w,E,h]
  have hWword : W=17::w::E := hWouter.trans (congrArg (List.cons 17) hInner)
  have hWE : bounded (w::E) := by
    intro x hx
    apply hW x
    rw [hWword]
    exact List.mem_cons_of_mem 17 hx
  have hE : bounded E := fun x hx => hWE x (List.mem_cons_of_mem w hx)
  have hr : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
    (fun x hx => hE x (List.mem_reverse.mp hx))
  have hsmall := thirteen_small_next_scalar w (exitCarry E.reverse 1) hw hr
  have hWEzero : exitCarry (w::E).reverse 1=0 := by
    simpa only [List.reverse_cons,exit_append,exitCarry] using hsmall.1
  have hm58 : phase58Prefix (17::w::E)=R++[10] := by
    simpa only [hWword] using h58
  obtain ⟨K,hRword0,hK,hcut58,hqport⟩ :=
    ffba_six_eleven_phase58_cut w E R hWE hR hm58 hRport
  have hRword : R=14::s::K := by
    simpa only [hWEzero,hsmall.2.2.1,Nat.add_zero,s] using hRword0
  have hfullCut : List.zipWith (·+·) (digits E 0++[4+exitCarry E 0])
      ((w+exitCarry E.reverse 1)::(digits E.reverse 1).reverse)=K++[10] := by
    change List.zipWith (·+·)
      (digits E ((w+1)/10)++[4+exitCarry E ((w+1)/10)])
      (((w+exitCarry E.reverse 1)%10)::(digits E.reverse 1).reverse)=K++[10] at hcut58
    simpa only [hsmall.2.1,hsmall.2.2.2] using hcut58
  have hLater := thirteen_later_scalar z p e k q (A.headD 0) h w s
    hp he hh hRows rfl rfl
  exact ⟨hKeep,hWdef,h58,hRport,A,D,X,H,E,K,z,p,e,k,q,h,w,s,
    hTword,hBword,hXdef,hzdef,hpdef,hedef,hZword,rfl,rfl,hWword,hRword,
    hE,hK,hz,hp,he,hh,hw,hRows,hLater,hfullCut⟩

def ThirteenActualTrace (Q : Nat → List Nat) : Prop :=
  ∃ V B : List Nat, ThirteenFiftyEightSources ((Q 53).tail.tail) V B
    (Q 57) (Q 58) (Q 59)

/-- Preserve the complete universal late producers. The upper13 premise
is conditional and concerns the same actual Q53 following cell. -/
theorem three_sixty_head_thirteen_sources
    (Q : Nat → List Nat) (hSixty : ThreeSixtySourceTrace Q)
    (hUniform : FiftySixSixtyTrace Q) (hRows : FiftySixSixtyHeadRows Q)
    (hFive : (Q 53).tail.headD 0=5)
    (hThirteen : (Q 53).tail.tail.headD 0=13) :
    (ThreeSixtySourceTrace Q ∧ FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q) ∧
    ThirteenActualTrace Q ∧ (Q 53).tail.tail.tail≠[] ∧
    ((Q 53).tail.tail.tail.headD 0≤13 → (Q 53).tail.tail.tail.headD 0≤10) := by
  have hSixtyFull := hSixty
  have hUniformFull := hUniform
  obtain ⟨z,s,t,q,a,d,R0,X0,J0,Y0,S0,T,V,B,
    h49,h50,h51,h52,h53,hST,h54word,h55,h56word,
    hR0,hX0,hJ0,hY0,hS0,hT,hTne,hV,hB,hBne,
    ht,hq,hS0r,hTf,hBf,hVdef,ha,hd,hMap54,hBlen,
    hMap50,hMap52,hRows60,hRows52,hRows50⟩ := hSixty
  have hs : s=5 := by simpa only [h53,hST,List.tail_cons,List.headD_cons] using hFive
  have hTactual : (Q 53).tail.tail=T := by simp only [h53,hST,List.tail_cons]
  have hHead : T.headD 0=13 := by simpa only [hTactual] using hThirteen
  have hselected := ffba_six_late_repeated_five_row s t q a d hRows60 hs
  have h54actual : phase54Prefix (11::V)=11::B := by
    simpa only [hselected.2.2.1] using hMap54
  have h56actual : Q 56=3::aligned B 1 0 := by
    simpa only [hselected.2.2.2] using h56word
  obtain ⟨hEdges,h56b,h57b,h58b,h59b,h60b,h61b,
    hMap56,h57f,h57r,h58def,hMap58,h59f,h59r,h60def,hMap60⟩ := hUniform
  have hI : bounded (aligned B 1 0) := by
    intro x hx
    apply h56b x
    rw [h56actual]
    exact List.mem_cons_of_mem 3 hx
  have h56map : phase56Prefix (3::aligned B 1 0)=Q 57++[16] := by
    simpa only [h56actual] using hMap56
  have h56head : (Q 56).headD 0=3 := by simp only [h56actual,List.headD_cons]
  have h57port := ffba_six_late_repeated_phase56_port Q hRows h56head
  have h59port := ffba_six_eleven_phase59_port Q hRows
  have hbase := phase54_fiftysix_head_thirteen_sources T V B (Q 57)
    hT hV hB hI h57b hHead hVdef h54actual h56map h57port
  have hfull := phase54_fiftyeight_head_thirteen_sources T V B (Q 57) (Q 58) (Q 59)
    hbase h57port h58b h59b h58def hMap58 h59port
  have hFollowing : T.tail.headD 0≤13 → T.tail.headD 0≤10 := by
    intro hTail13
    exact (thirteen_following_of_bound T V B (Q 57) hbase hTail13).2.2
  have hTailne : T.tail≠[] := by
    obtain ⟨A,C,D,X,H,z1,p1,e1,k1,q1,hTword,hVword,hBword,hCdef,hDdef,hXdef,
      hA,hC,hD,hX,hH,hAne,_⟩ := hbase.2.2.2
    simpa only [hTword,List.tail_cons] using hAne
  have hTrace : ThirteenActualTrace Q := by
    refine ⟨V,B,?_⟩
    simpa only [hTactual] using hfull
  exact ⟨⟨hSixtyFull,hUniformFull,hRows⟩,hTrace,
    by simpa only [hTactual] using hTailne,
    by simpa only [hTactual] using hFollowing⟩

def SevenSixZeroLateThirteenFacts (Q : Nat → List Nat) : Prop :=
  (Q 53).tail.tail.headD 0=13 →
    ThirteenActualTrace Q ∧ (Q 53).tail.tail.tail≠[] ∧
    ((Q 53).tail.tail.tail.headD 0≤13 → (Q 53).tail.tail.tail.headD 0≤10)

theorem seven_six_zero_late_thirteen
    (Q : Nat → List Nat) (hLeading : SevenSixZeroLeadingTrace Q)
    (hSixty : ThreeSixtySourceTrace Q) (hUniform : FiftySixSixtyTrace Q)
    (hHeadRows : FiftySixSixtyHeadRows Q) :
    (((SevenSixZeroLeadingTrace Q ∧ ThreeSixtySourceTrace Q ∧
      FiftySixSixtyTrace Q ∧ FiftySixSixtyHeadRows Q ∧
      SevenSixZeroLateHeadFacts Q) ∧ SevenSixZeroLateRepeatedFacts Q) ∧
      SevenSixZeroLateElevenFacts Q) ∧ SevenSixZeroLateThirteenFacts Q := by
  have hkeep := seven_six_zero_late_eleven Q hLeading hSixty hUniform hHeadRows
  have hFive : (Q 53).tail.headD 0=5 := by
    obtain ⟨L,M,P,A,K,D,R,E,U,F,T,h43,h44,h45,h46,h47,h48,h49,
      h50,h51,h52,h53,_⟩ := hLeading
    simp only [h53,List.tail_cons,List.headD_cons]
  refine ⟨hkeep,?_⟩
  intro hThirteen
  exact (three_sixty_head_thirteen_sources Q hSixty hUniform hHeadRows hFive hThirteen).2

theorem returning_phase43_seven_six_zero_late_thirteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    (
    (
(
    (
    (((((((SevenContinuationTrace Q ∧ SevenPhase42LowerTrace Q ∧
      (Q 49).headD 0≠2) ∧ (Q 49).headD 0=7) ∧
      SevenSevenEarlierTrace Q) ∧ SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧ SevenSixZeroFollowingTrace Q) ∧
      SevenSixZeroLeadingTrace Q
    ) ∧ SevenSixZeroLateHeadFacts Q
    ) ∧ SevenSixZeroLateRepeatedFacts Q
    ) ∧ SevenSixZeroLateElevenFacts Q
    ) ∧ SevenSixZeroLateThirteenFacts Q := by
  have hkeep := returning_phase43_seven_six_zero_late_eleven Q h hsix hp hk7 h6
  have hprior := hkeep.1.1.1
  have hUniform := hprior.1.1.1.2
  have hnew := seven_six_zero_late_thirteen Q hprior.2 hprior.1.1.2.2.2
    hUniform.2.1 hUniform.2.2.1
  exact ⟨hkeep,hnew.2⟩


theorem returning_phase12_two_second9_seven_six_zero_late_thirteen
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (hrow12 : Q 12=P++[2])
    (h9 : (Q 33).tail.headD 0=9)
    (hk7 : (Q 43).tail.headD 0=7)
    (h6 : (Q 49).tail.headD 0=6) :
    (
    (
(
    (
    (((((((SecondNineContinuationTrace Q ∧ SevenContinuationTrace Q ∧
      SevenPhase42LowerTrace Q ∧ (Q 49).headD 0≠2) ∧
      (Q 49).headD 0=7) ∧ SevenSevenEarlierTrace Q) ∧
      SevenSevenSameJTrace Q) ∧
      FiftyFourFiftyFiveTrace Q ∧ FiftySixSixtyTrace Q ∧
      FiftySixSixtyHeadRows Q ∧ SevenSevenSixtyAlternative Q) ∧
      SevenSevenSixtyRefined Q) ∧ SevenSixZeroFollowingTrace Q) ∧
      SevenSixZeroLeadingTrace Q
    ) ∧ SevenSixZeroLateHeadFacts Q
    ) ∧ SevenSixZeroLateRepeatedFacts Q
    ) ∧ SevenSixZeroLateElevenFacts Q
    ) ∧ SevenSixZeroLateThirteenFacts Q := by
  have hkeep := returning_phase12_two_second9_seven_six_zero_late_eleven Q h P hrow12 h9 hk7 h6
  have hprior := hkeep.1.1.1
  have hUniform := hprior.1.1.1.2
  have hnew := seven_six_zero_late_thirteen Q hprior.2 hprior.1.1.2.2.2
    hUniform.2.1 hUniform.2.2.1
  exact ⟨hkeep,hnew.2⟩


end PhaseFortyThreeSevenSixZeroLateThirteen
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateThirteen.phase54_fiftysix_head_thirteen_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateThirteen.thirteen_following_of_bound
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateThirteen.phase54_fiftysix_head_thirteen_following
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateThirteen.phase54_fiftyeight_head_thirteen_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateThirteen.three_sixty_head_thirteen_sources
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateThirteen.seven_six_zero_late_thirteen
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateThirteen.returning_phase43_seven_six_zero_late_thirteen
#print axioms UniformCapLeftTailDynamics.PhaseFortyThreeSevenSixZeroLateThirteen.returning_phase12_two_second9_seven_six_zero_late_thirteen

