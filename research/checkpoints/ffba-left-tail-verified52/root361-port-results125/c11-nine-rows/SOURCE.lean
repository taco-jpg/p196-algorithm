import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightFiftyOriginalElevenPositiveCoupling
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSeventeenElevenZeroFollowingExclusion

/-! Original C11: eliminate the positive state-nine / zero-reverse row
using the SAME remaining phase48 map. Join the independently established
zero-port exclusion to obtain nine rows without an added port hypothesis.
The complete original predecessor record is retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseFiftyThreeSeventeenHeadSeventeenCollar
open PhaseFiftyThreeSeventeenElevenFollowingSix
open PhaseFiftyThreeSeventeenElevenZeroFollowingExclusion
open PhaseFortyEightFiftyOriginalElevenPositiveCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyEightFiftyOriginalElevenNineRows

abbrev PositiveElevenNineRow (n v a beta z s x : Nat) : Prop :=
  (n=10 ∧ v=10 ∧ a=9 ∧ beta=1 ∧ z=1 ∧ s=0 ∧ x=4) ∨
  (n=10 ∧ v=10 ∧ a=10 ∧ beta=1 ∧ z=3 ∧ s=0 ∧ x=8) ∨
  (n=10 ∧ v=10 ∧ a=10 ∧ beta=1 ∧ z=3 ∧ s=1 ∧ x=9) ∨
  (n=10 ∧ v=10 ∧ a=11 ∧ beta=1 ∧ z=5 ∧ s=1 ∧ x=4) ∨
  (n=10 ∧ v=10 ∧ a=12 ∧ beta=1 ∧ z=7 ∧ s=1 ∧ x=8) ∨
  (n=10 ∧ v=15 ∧ a=9 ∧ beta=0 ∧ z=1 ∧ s=0 ∧ x=4) ∨
  (n=14 ∧ v=12 ∧ a=12 ∧ beta=1 ∧ z=11 ∧ s=0 ∧ x=4) ∨
  (n=14 ∧ v=12 ∧ a=13 ∧ beta=1 ∧ z=13 ∧ s=0 ∧ x=8) ∨
  (n=14 ∧ v=12 ∧ a=13 ∧ beta=1 ∧ z=13 ∧ s=1 ∧ x=9)

private theorem state_nine_scalar_head
    (u gamma q : Nat) (hu0 : 8≤u) (hu9 : u≤9)
    (hg : gamma≤1) (hq : q≤1) (hport : (u+gamma)/10=0) :
    14≤((u+1)%10+(u+gamma)%10)%10+(7+q)%10 := by
  have hu : u=8 ∨ u=9 := by omega
  have hc : gamma=0 ∨ gamma=1 := by omega
  have hqc : q=0 ∨ q=1 := by omega
  rcases hu with rfl|rfl <;> rcases hc with rfl|rfl <;>
    rcases hqc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hport ⊢ <;> omega

theorem phase48_state_nine_zero_reverse_impossible
    (V T : List Nat)
    (hV : bounded V)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned V 1 1))
    (hState : Terminal16State (V++[10,13]) 9)
    (hReverse : exitCarry V.reverse 1=0)
    (hTargetReverse : exitCarry T.reverse 0=0)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned V 1 1)
      0 0 ((7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 0)%10)
      2=T++[4]) : False := by
  have hNe : V≠[] := by
    intro hz
    have hOneZero : (1:Nat)=0 := by
      simpa only [hz,List.reverse_nil,exitCarry] using hReverse
    omega
  obtain ⟨u,U,hWord⟩ := List.exists_cons_of_ne_nil hNe
  have hU : bounded U := by
    intro x hx
    apply hV x
    rw [hWord]
    exact List.mem_cons_of_mem u hx
  let gamma := exitCarry U.reverse 1
  have hg : gamma≤1 :=
    exit_bound U.reverse 1 (by decide)
      (fun x hx => hU x (List.mem_reverse.mp hx))
  have hPort : (u+gamma)/10=0 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,gamma] using hReverse
  have hu9 : u≤9 := by omega
  have hLower := (terminal16_head_bounds (V++[10,13]) 9 hState).1
  have hu0 : 8≤u := by
    simp only [hWord,List.cons_append,List.headD_cons] at hLower
    omega
  let I := N152CarrySeparation.NeutralRunInverse.aligned V 1 1
  let q := exitCarry I.reverse 0
  have hq : q≤1 :=
    exit_bound I.reverse 0 (by decide)
      (fun x hx => hImage x (List.mem_reverse.mp hx))
  let g := (u+1)%10+(u+gamma)%10
  have hI : I=g::N152CarrySeparation.NeutralRunInverse.aligned U ((u+1)/10) 1 := by
    simp only [I,hWord,N152CarrySeparation.NeutralRunInverse.aligned_cons,g,gamma]
  have hHead : g%10+(7+q)%10=(T++[4]).headD 0 := by
    have hh := congrArg (fun Z : List Nat => Z.headD 0) hMap
    change (paddedScan I 0 0 ((7+q)%10) 2).headD 0=(T++[4]).headD 0 at hh
    rw [hI,padded_scan_cons] at hh
    simpa only [List.headD_cons,Nat.add_zero] using hh
  have hTargetHead : 14≤(T++[4]).headD 0 := by
    rw [←hHead]
    exact state_nine_scalar_head u gamma q hu0 hu9 hg hq hPort
  cases T with
  | nil =>
    simp only [List.nil_append,List.headD_cons] at hTargetHead
    omega
  | cons t R =>
    have ht : 14≤t := by
      simpa only [List.cons_append,List.headD_cons] using hTargetHead
    have htr : (t+exitCarry R.reverse 0)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hTargetReverse
    omega

theorem original_c11_positive_nine_rows
    (Q : Nat → List Nat) (C D E F K R A B X S W : List Nat)
    (v a : Nat) (V : List Nat)
    (h : SeventeenElevenPositiveCouplingData Q C D E F K R A B X S W v a V) :
    PositiveElevenNineRow (S.headD 0) v a (exitCarry V.reverse 1)
      (S.tail.headD 0) (exitCarry S.tail.tail.reverse 0) (X.tail.headD 0) := by
  have hNo : ¬(v=10 ∧ a=13 ∧ exitCarry V.reverse 1=0 ∧
      exitCarry S.tail.tail.reverse 0=0) := by
    rintro ⟨hv,ha,hBeta,hTarget⟩
    have hState : Terminal16State (V++[10,13]) 9 := by
      simpa only [hv,ha,Nat.reduceSub] using h.state_predecessor
    have hThirteen : exitCarry (13::V).reverse 1=1 := by
      simp only [List.reverse_cons,exit_append,exitCarry,hBeta,
        Nat.reduceAdd,Nat.reduceDiv]
    have hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned V 1 1)
        0 0 ((7+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned V 1 1).reverse 0)%10)
        2=S.tail.tail++[4] := by
      simpa only [hv,ha,hBeta,hThirteen,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using h.residual48
    exact phase48_state_nine_zero_reverse_impossible V S.tail.tail
      h.bounded_predecessor h.image_predecessor_bounded hState hBeta hTarget hMap
  have hRows := h.rows
  unfold PositiveElevenRow at hRows
  unfold PositiveElevenNineRow
  omega

theorem original_head17_eleven_nine_predecessor
    (Q : Nat → List Nat) (C D E F K R A B : List Nat)
    (h : SeventeenHeadSeventeenData Q C D E F K R A B)
    (hEleven : C.headD 0=11)
    (hsix : (Q 37).tail.headD 0=6)
    (hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)
    (hk7 : (Q 43).tail.headD 0=7) :
    ∃ (X S W : List Nat) (v a : Nat) (V : List Nat),
      SeventeenElevenPositiveCouplingData Q C D E F K R A B X S W v a V ∧
      PositiveElevenNineRow (S.headD 0) v a (exitCarry V.reverse 1)
        (S.tail.headD 0) (exitCarry S.tail.tail.reverse 0) (X.tail.headD 0) := by
  have hReturn : ReturningLeftCap 0 Q := h.earlier.earlier.returning
  obtain ⟨X,S,hPort⟩ :=
    phase53_head17_eleven_original_k7_positive_following
      Q C D E F K R A B hReturn hsix hp hk7 h hEleven
  obtain ⟨W,v,a,V,hFull⟩ :=
    original_c11_positive_coupled_predecessor Q C D E F K R A B X S
      hPort.earlier hsix hp hk7 hPort.following47_reverse
  exact ⟨X,S,W,v,a,V,hFull,
    original_c11_positive_nine_rows Q C D E F K R A B X S W v a V hFull⟩

#print axioms phase48_state_nine_zero_reverse_impossible
#print axioms original_c11_positive_nine_rows
#print axioms original_head17_eleven_nine_predecessor
end PhaseFortyEightFiftyOriginalElevenNineRows
end UniformCapLeftTailDynamics
