import P196.UniformCapLeftTailDynamics.RootEightPhaseFortySixOriginalElevenPositivePredecessor
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightFiftyOriginalElevenNineRows

/-! Remove the actual phase45 predecessor17,16 using its original44 state,
its complete phase46 residual and the established positive nine-row coupling.
The whole predecessor carrier and both original traces remain retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseFortyEightFiftyOriginalElevenPositiveCoupling
open PhaseFortyEightFiftyOriginalElevenNineRows
open PhaseFortySixOriginalElevenPositivePredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseFortySixOriginalElevenSevenRows

abbrev PositiveC11Earlier46SevenRow (v b u beta : Nat) : Prop :=
  (v=10 ∧ b=13 ∧ u=6 ∧ beta=0) ∨
  (v=15 ∧ b=13 ∧ u=8 ∧ beta=1) ∨
  (v=12 ∧ b=13 ∧ u=2 ∧ beta=1) ∨
  (v=12 ∧ b=13 ∧ u=7 ∧ beta=0) ∨
  (v=10 ∧ b=17 ∧ u=11 ∧ beta=1) ∨
  (v=12 ∧ b=17 ∧ u=12 ∧ beta=1) ∨
  (v=12 ∧ b=17 ∧ u=17 ∧ beta=0)

private theorem state_nine_low_one_scalar
    (t r q a : Nat) (ht8 : 8≤t) (ht9 : t≤9)
    (hr : r≤1) (hq : q≤1) (hport : (t+r)/10=0)
    (ha9 : 9≤a) (ha12 : a≤12)
    (hhead : ((t+1)%10+(t+r)%10+1)%10+
      (13+((t+1)%10+(t+r)%10+q)/10)%10=a) :
    t=8 ∧ r=0 := by
  have htc : t=8 ∨ t=9 := by omega
  have hrc : r=0 ∨ r=1 := by omega
  have hqc : q=0 ∨ q=1 := by omega
  rcases htc with rfl|rfl <;> rcases hrc with rfl|rfl <;>
    rcases hqc with rfl|rfl <;>
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hport hhead ⊢ <;>
    omega

private theorem state_nine_low_one_target_impossible
    (T V : List Nat) (a : Nat)
    (hT : bounded T)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1))
    (hState : Terminal16State (T++[16,16]) 9)
    (hReverse : exitCarry T.reverse 1=0)
    (ha9 : 9≤a) (ha12 : a≤12)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1)
      1 1 ((13+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1)%10)
      4=a::V) : False := by
  have hNe : T≠[] := by
    intro hz
    have hh : (1:Nat)=0 := by
      simpa only [hz,List.reverse_nil,exitCarry] using hReverse
    omega
  obtain ⟨t,U,hWord⟩ := List.exists_cons_of_ne_nil hNe
  have hU : bounded U := by
    intro x hx
    apply hT x
    rw [hWord]
    exact List.mem_cons_of_mem t hx
  let r := exitCarry U.reverse 1
  have hr : r≤1 :=
    exit_bound U.reverse 1 (by decide)
      (fun x hx => hU x (List.mem_reverse.mp hx))
  have hPort : (t+r)/10=0 := by
    simpa only [hWord,List.reverse_cons,exit_append,exitCarry,r] using hReverse
  have ht9 : t≤9 := by omega
  have hLower := (terminal16_head_bounds (T++[16,16]) 9 hState).1
  have ht8 : 8≤t := by
    simp only [hWord,List.cons_append,List.headD_cons] at hLower
    omega
  let I := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
  let g := (t+1)%10+(t+r)%10
  let G := N152CarrySeparation.NeutralRunInverse.aligned U ((t+1)/10) 1
  have hI : I=g::G := by
    simp only [I,hWord,N152CarrySeparation.NeutralRunInverse.aligned_cons,g,r,G]
  have hG : bounded G := by
    intro x hx
    have hh : bounded I := hImage
    apply hh x
    rw [hI]
    exact List.mem_cons_of_mem g hx
  let q := exitCarry G.reverse 1
  have hq : q≤1 :=
    exit_bound G.reverse 1 (by decide)
      (fun x hx => hG x (List.mem_reverse.mp hx))
  have hHead : (g+1)%10+(13+(g+q)/10)%10=a := by
    have hh := congrArg (fun Z : List Nat => Z.headD 0) hMap
    change (paddedScan I 1 1 ((13+exitCarry I.reverse 1)%10) 4).headD 0=a at hh
    simpa only [hI,List.reverse_cons,exit_append,exitCarry,
      padded_scan_cons,List.headD_cons,q] using hh
  have hCell := state_nine_low_one_scalar t r q a ht8 ht9 hr hq hPort ha9 ha12
    (by simpa only [g] using hHead)
  have hUr : exitCarry U.reverse 1=0 := hCell.2
  have hTailReverse : exitCarry (U++[16,16]).reverse 1=0 := by
    simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
      List.nil_append,List.cons_append,exit_append,exitCarry,
      Nat.reduceAdd,Nat.reduceDiv] using hUr
  have hDeficit : Terminal16State ((9-1)::(U++[16,16])) 9 := by
    simpa only [hWord,hCell.1,List.cons_append,Nat.reduceSub] using hState
  exact terminal16_deficit_reverse_zero_impossible (U++[16,16]) 9
    (by decide) hDeficit hTailReverse


theorem original_c11_phase46_seventeen_sixteen_impossible
    (Q : Nat → List Nat) (C D E F K R A B X S W : List Nat)
    (v a : Nat) (V P : List Nat) (b u : Nat) (T : List Nat)
    (h : SeventeenElevenPositivePhase46Data Q C D E F K R A B X S W v a V P b u T)
    (hb : b=17) (hu : u=16) : False := by
  have hRows := h.rows
  unfold PositiveC11Earlier46Row at hRows
  have hv : v=10 := by omega
  have hReverse : exitCarry T.reverse 1=0 := by omega
  have hNine := original_c11_positive_nine_rows
    Q C D E F K R A B X S W v a V h.earlier
  unfold PositiveElevenNineRow at hNine
  have ha : 9≤a ∧ a≤12 := by omega
  have hState16 : Terminal16State (16::(T++[16,16])) 7 := by
    simpa only [hb,hu,Nat.reduceSub,List.cons_append] using h.state_after_first
  have hState : Terminal16State (T++[16,16]) 9 := by
    have hh := terminal16_normal_step (T++[16,16]) 7 16 hState16
      (by decide) (by decide)
    simpa only [Nat.reduceSub] using hh
  have hSixteen : exitCarry (16::T).reverse 1=1 := by
    simp only [List.reverse_cons,exit_append,exitCarry,hReverse,
      Nat.reduceAdd,Nat.reduceDiv]
  have hImage :
      bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) := by
    simpa only [hu,Nat.reduceAdd,Nat.reduceDiv] using h.image_predecessor45_bounded
  have hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1)
      1 1 ((13+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 1)%10)
      4=a::V := by
    simpa only [hb,hu,hReverse,hSixteen,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      using h.residual46
  exact state_nine_low_one_target_impossible T V a
    h.bounded_predecessor45 hImage hState hReverse ha.1 ha.2 hMap

theorem original_c11_positive_phase46_seven_predecessor
    (Q : Nat → List Nat) (C D E F K R A B X S W : List Nat)
    (v a : Nat) (V : List Nat)
    (h : SeventeenElevenPositiveCouplingData Q C D E F K R A B X S W v a V) :
    ∃ (P : List Nat) (b u : Nat) (T : List Nat),
      SeventeenElevenPositivePhase46Data Q C D E F K R A B X S W v a V P b u T ∧
      PositiveC11Earlier46SevenRow v b u (exitCarry T.reverse 1) ∧
      PositiveElevenNineRow (S.headD 0) v a (exitCarry V.reverse 1)
        (S.tail.headD 0) (exitCarry S.tail.tail.reverse 0) (X.tail.headD 0) := by
  obtain ⟨P,b,u,T,hFull⟩ := original_c11_positive_phase46_predecessor
    Q C D E F K R A B X S W v a V h
  have hNo : ¬(b=17 ∧ u=16) := by
    rintro ⟨hb,hu⟩
    exact original_c11_phase46_seventeen_sixteen_impossible
      Q C D E F K R A B X S W v a V P b u T hFull hb hu
  have hRows := hFull.rows
  have hSeven : PositiveC11Earlier46SevenRow v b u (exitCarry T.reverse 1) := by
    unfold PositiveC11Earlier46Row at hRows
    unfold PositiveC11Earlier46SevenRow
    omega
  exact ⟨P,b,u,T,hFull,hSeven,
    original_c11_positive_nine_rows Q C D E F K R A B X S W v a V h⟩

#print axioms original_c11_phase46_seventeen_sixteen_impossible
#print axioms original_c11_positive_phase46_seven_predecessor

end PhaseFortySixOriginalElevenSevenRows
end UniformCapLeftTailDynamics
