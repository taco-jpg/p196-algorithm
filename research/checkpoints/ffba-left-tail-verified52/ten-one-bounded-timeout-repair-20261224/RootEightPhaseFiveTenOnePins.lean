import P196.UniformCapLeftTailDynamics.RootEightPhaseNineOtherArithmetic
import P196.UniformCapLeftTailDynamics.OpeningSixthProjection
import P196.UniformCapLeftTailDynamics.OpeningSixthLateEdges

/-! Same-return pullback of the remaining phase-nine arm.
The actual fourth bound is an explicit premise; the root consumer supplies
it from the full phase-four prefix rather than an independent port choice. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal
open OpeningSixthContinuationInternal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem ten_one_range_finite :
    ∀ (v : Fin 17) (q : Fin 2),
      (v.val+q.val)/10=1 →
      (v.val+q.val)%10+(v.val+1)%10≤14 := by
  decide +kernel

private theorem ten_one_second_range_finite :
    ∀ (v : Fin 15) (q : Fin 2),
      2+(v.val+q.val)/10+v.val%10≤12 := by
  decide +kernel

private theorem ten_one_nine_pair_bounds (w c a : Nat)
    (h : PhaseNineOtherArithmetic.NinePair w c a) : c≤1 ∧ a≤1 := by
  rcases h with ⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩ <;>
    decide

private theorem ten_one_late_finite :
    ∀ (w7 : Fin 13) (c7 q8 c9 a11 : Fin 2),
      let v8 := (w7.val+c7.val)%10+w7.val%10
      let w9 := 5+(v8+q8.val)/10+v8%10
      (w7.val+c7.val)/10=1 →
      PhaseNineOtherArithmetic.NinePair w9 c9.val a11.val →
      (w7.val=10 ∧ c7.val=0 ∧ v8=0 ∧ w9=5 ∧ c9.val=1 ∧ a11.val=1) ∨
      (w7.val=11 ∧ v8=2+c7.val ∧ w9=7+c7.val ∧ c9.val=0 ∧ a11.val=0) := by
  unfold PhaseNineOtherArithmetic.NinePair
  decide +kernel

private theorem ten_one_early_finite :
    ∀ (v5 : Fin 17) (q5 q6 : Fin 2),
      let v6 := (v5.val+q5.val)%10+(v5.val+1)%10
      let w7 := 2+(v6+q6.val)/10+v6%10
      (v5.val+q5.val)/10=1 →
      (w7=10 → v5.val=13 ∧ q5.val=1 ∧ v6=8) ∧
      (w7=11 → v5.val=14 ∧ q5.val=0 ∧ v6=9 ∧ q6.val=0) := by
  decide +kernel

private theorem ten_one_second_range (v q w : Nat)
    (hv : v≤14) (hq : q≤1) (hw : w=2+(v+q)/10+v%10) : w≤12 := by
  subst w
  exact ten_one_second_range_finite
    ⟨v,Nat.lt_succ_of_le hv⟩ ⟨q,Nat.lt_succ_of_le hq⟩

private theorem ten_one_early_pullback (v5 q5 v6 q6 w7 : Nat)
    (hv5 : v5≤16) (hq5 : q5≤1) (hq6 : q6≤1)
    (hone : (v5+q5)/10=1)
    (hV6 : v6=(v5+q5)%10+(v5+1)%10)
    (hW7 : w7=2+(v6+q6)/10+v6%10) :
    (w7=10 → v5=13 ∧ q5=1 ∧ v6=8) ∧
    (w7=11 → v5=14 ∧ q5=0 ∧ v6=9 ∧ q6=0) := by
  subst v6
  subst w7
  exact ten_one_early_finite ⟨v5,Nat.lt_succ_of_le hv5⟩
    ⟨q5,Nat.lt_succ_of_le hq5⟩ ⟨q6,Nat.lt_succ_of_le hq6⟩ hone

private theorem ten_one_first_range (v q V : Nat)
    (hv : v≤16) (hq : q≤1) (hcarry : (v+q)/10=1)
    (hV : V=(v+q)%10+(v+1)%10) : V≤14 := by
  subst V
  exact ten_one_range_finite
    ⟨v,Nat.lt_succ_of_le hv⟩ ⟨q,Nat.lt_succ_of_le hq⟩ hcarry

private theorem ten_one_late_pullback
    (w7 c7 v8 q8 w9 c9 a11 : Nat)
    (hw7 : w7≤12) (hc7 : c7≤1) (hv8 : v8≤18) (hq8 : q8≤1)
    (ha7 : (w7+c7)/10=1)
    (hV8 : v8=(w7+c7)%10+w7%10)
    (hW9 : w9=5+(v8+q8)/10+v8%10)
    (hlate : PhaseNineOtherArithmetic.NinePair w9 c9 a11) :
    (w7=10 ∧ c7=0 ∧ v8=0 ∧ w9=5 ∧ c9=1 ∧ a11=1) ∨
    (w7=11 ∧ v8=2+c7 ∧ w9=7+c7 ∧ c9=0 ∧ a11=0) := by
  have hbits := ten_one_nine_pair_bounds w9 c9 a11 hlate
  subst v8
  subst w9
  exact ten_one_late_finite ⟨w7,Nat.lt_succ_of_le hw7⟩
    ⟨c7,Nat.lt_succ_of_le hc7⟩ ⟨q8,Nat.lt_succ_of_le hq8⟩
    ⟨c9,Nat.lt_succ_of_le hbits.1⟩ ⟨a11,Nat.lt_succ_of_le hbits.2⟩
    ha7 hlate

private theorem ten_one_arithmetic
    (v5 q5 v6 q6 w7 c7 v8 q8 w9 c9 a11 : Nat)
    (hv5 : v5≤16) (hq5 : q5≤1) (hv6 : v6≤18) (hq6 : q6≤1)
    (hc7 : c7≤1) (hv8 : v8≤18) (hq8 : q8≤1)
    (hone : (v5+q5)/10=1)
    (hV6 : v6=(v5+q5)%10+(v5+1)%10)
    (hW7 : w7=2+(v6+q6)/10+v6%10)
    (ha7 : (w7+c7)/10=1)
    (hV8 : v8=(w7+c7)%10+w7%10)
    (hW9 : w9=5+(v8+q8)/10+v8%10)
    (hlate : PhaseNineOtherArithmetic.NinePair w9 c9 a11) :
    (v5=13 ∧ q5=1 ∧ v6=8 ∧ w7=10 ∧ c7=0 ∧
      v8=0 ∧ w9=5 ∧ c9=1 ∧ a11=1) ∨
    (v5=14 ∧ q5=0 ∧ v6=9 ∧ q6=0 ∧ w7=11 ∧
      v8=2+c7 ∧ w9=7+c7 ∧ c9=0 ∧ a11=0) := by
  have hv6small := ten_one_first_range v5 q5 v6 hv5 hq5 hone hV6
  have hw7 := ten_one_second_range v6 q6 w7 hv6small hq6 hW7
  have hearly := ten_one_early_pullback v5 q5 v6 q6 w7 hv5 hq5 hq6 hone hV6 hW7
  have hl := ten_one_late_pullback w7 c7 v8 q8 w9 c9 a11
    hw7 hc7 hv8 hq8 ha7 hV8 hW9 hlate
  rcases hl with h10|h11
  · obtain ⟨hw7,hc7,hv8,hw9,hc9,ha11⟩ := h10
    have hp := hearly.1 hw7
    exact Or.inl ⟨hp.1,hp.2.1,hp.2.2,hw7,hc7,hv8,hw9,hc9,ha11⟩
  · obtain ⟨hw7,hv8,hw9,hc9,ha11⟩ := h11
    have hp := hearly.2 hw7
    exact Or.inr ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,hw7,hv8,hw9,hc9,ha11⟩

theorem returning_phase5_ten_one_bounded_fourth_pins
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length) (hv5 : tail3 (Q 5)≤16)
    (hw5 : tail2 (Q 5)=10) (hz5 : tail1 (Q 5)=9)
    (hx5 : tail0 (Q 5)=10) (hc5 : thirdInlet Q 5=1)
    (ha7 : thirdOutlet Q 7=1)
    (hlate : PhaseNineOtherArithmetic.NinePair (tail2 (Q 9))
      (thirdInlet Q 9) (thirdOutlet Q 11)) :
    (tail3 (Q 5)=13 ∧ fourthInlet Q 5=1 ∧ tail3 (Q 6)=8 ∧
      tail2 (Q 7)=10 ∧ thirdInlet Q 7=0 ∧ tail3 (Q 8)=0 ∧
      tail2 (Q 9)=5 ∧ thirdInlet Q 9=1 ∧ thirdOutlet Q 11=1) ∨
    (tail3 (Q 5)=14 ∧ fourthInlet Q 5=0 ∧ tail3 (Q 6)=9 ∧
      fourthInlet Q 6=0 ∧ tail2 (Q 7)=11 ∧
      tail3 (Q 8)=2+thirdInlet Q 7 ∧ tail2 (Q 9)=7+thirdInlet Q 7 ∧
      thirdInlet Q 9=0 ∧ thirdOutlet Q 11=0) := by
  have hwidth : ∀ t, t<228 → 5≤(Q t).length := by
    intro t ht
    rw [returning_left_constant_width 0 Q h t ht]
    exact hw
  have hp45 := prefix4_exit (Q 5) (hwidth 5 (by decide)) (tableFrame 5).lowIn
  change fourthInlet Q 5=(tail4 (Q 5)+
    exitCarry (prefix5 (Q 5)) (tableFrame 5).lowIn)/10 at hp45
  have hp35 := prefix3_exit (Q 5) (by have := hwidth 5 (by decide); omega)
    (tableFrame 5).lowIn
  change thirdInlet Q 5=(tail3 (Q 5)+fourthInlet Q 5)/10 at hp35
  have hone : (tail3 (Q 5)+fourthInlet Q 5)/10=1 := by
    rw [←hp35,hc5]
  have h5 := returning_four_tail 0 Q h hw 5 (by decide)
  change FourTailStep false false 10 (tail4 (Q 5)) (tail3 (Q 5))
    (tail2 (Q 5)) (tail1 (Q 5)) (tail0 (Q 5))
    (exitCarry (prefix5 (Q 5)) (tableFrame 5).lowIn)
    (tail3 (Q 6)) (tail2 (Q 6)) (tail1 (Q 6)) (tail0 (Q 6)) at h5
  rw [hw5,hz5,hx5] at h5
  dsimp only [FourTailStep] at h5
  rw [←hp45] at h5
  rcases h5 with ⟨_,_,hv6,hthree5,hV6⟩
  change tail3 (Q 6)=(tail3 (Q 5)+fourthInlet Q 5)%10+
    (tail3 (Q 5)+1)%10 at hV6
  dsimp only [ThreeTailStep] at hthree5
  rw [←hp35,hc5] at hthree5
  rcases hthree5 with ⟨_,hq5,_,hpair5,hW6⟩
  change tail2 (Q 6)=2 at hW6
  dsimp only [TwoTailStep] at hpair5
  rcases hpair5 with ⟨_,_,_,_,_,_,_,_,hX6,hZ6⟩
  have hx6 := hX6 rfl
  change tail0 (Q 6)=2 at hx6
  change tail1 (Q 6)=0 at hZ6
  have hp36 := prefix3_exit (Q 6) (by have := hwidth 6 (by decide); omega)
    (tableFrame 6).lowIn
  change thirdInlet Q 6=(tail3 (Q 6)+fourthInlet Q 6)/10 at hp36
  have h6 := returning_three_tail 0 Q h hw 6 (by decide)
  change ThreeTailStep true false 2 (tail3 (Q 6)) (tail2 (Q 6))
    (tail1 (Q 6)) (tail0 (Q 6)) (fourthInlet Q 6)
    (tail2 (Q 7)) (tail1 (Q 7)) (tail0 (Q 7)) at h6
  rw [hW6,hZ6,hx6] at h6
  dsimp only [ThreeTailStep] at h6
  rw [←hp36] at h6
  rcases h6 with ⟨_,hq6,_,hpair6,hW7⟩
  change tail2 (Q 7)=(2+thirdInlet Q 6)%10+tail3 (Q 6)%10 at hW7
  dsimp only [TwoTailStep] at hpair6
  rcases hpair6 with ⟨_,_,_,_,hc6,_,_,_,hX7,hZ7⟩
  have hmod6 : (2+thirdInlet Q 6)%10=2+thirdInlet Q 6 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod6,hp36] at hW7
  have hquo6 : (2+thirdInlet Q 6)/10=0 := Nat.div_eq_of_lt (by omega)
  change tail1 (Q 7)=(0+(2+thirdInlet Q 6)/10)%10+2 at hZ7
  rw [hquo6] at hZ7
  have hz7 : tail1 (Q 7)=2 := by simpa using hZ7
  have hx7 := hX7 rfl
  change tail0 (Q 7)=(2+(0+(2+thirdInlet Q 6)/10)/10)%10+0 at hx7
  rw [hquo6] at hx7
  change tail0 (Q 7)=2 at hx7
  have h7 := phase7_values Q h hw (by rw [hx7]; decide)
  have hw8 : tail2 (Q 8)=5 := by
    have hh := h7.next_third
    rw [hz7,ha7] at hh
    exact hh
  have hb7 : secondOutlet Q 7=0 := by
    simp [secondOutlet,hz7,ha7]
  have hz8 : tail1 (Q 8)=4 := by
    have hh := h7.next_second
    rw [hx7,hb7] at hh
    exact hh
  have hp47 := prefix4_exit (Q 7) (hwidth 7 (by decide)) (tableFrame 7).lowIn
  change fourthInlet Q 7=(tail4 (Q 7)+
    exitCarry (prefix5 (Q 7)) (tableFrame 7).lowIn)/10 at hp47
  have hp37 := prefix3_exit (Q 7) (by have := hwidth 7 (by decide); omega)
    (tableFrame 7).lowIn
  change thirdInlet Q 7=(tail3 (Q 7)+fourthInlet Q 7)/10 at hp37
  have hfour7 := returning_four_tail 0 Q h hw 7 (by decide)
  change FourTailStep false true 4 (tail4 (Q 7)) (tail3 (Q 7))
    (tail2 (Q 7)) (tail1 (Q 7)) (tail0 (Q 7))
    (exitCarry (prefix5 (Q 7)) (tableFrame 7).lowIn)
    (tail3 (Q 8)) (tail2 (Q 8)) (tail1 (Q 8)) (tail0 (Q 8)) at hfour7
  rw [hz7,hx7] at hfour7
  dsimp only [FourTailStep] at hfour7
  rw [←hp47] at hfour7
  rcases hfour7 with ⟨_,_,hv8,_,hV8⟩
  rw [←hp37] at hV8
  change tail3 (Q 8)=(tail2 (Q 7)+thirdInlet Q 7)%10+
    tail2 (Q 7)%10 at hV8
  have hp38 := prefix3_exit (Q 8) (by have := hwidth 8 (by decide); omega)
    (tableFrame 8).lowIn
  change thirdInlet Q 8=(tail3 (Q 8)+fourthInlet Q 8)/10 at hp38
  have h8 := returning_three_tail 0 Q h hw 8 (by decide)
  change ThreeTailStep true false 8 (tail3 (Q 8)) (tail2 (Q 8))
    (tail1 (Q 8)) (tail0 (Q 8)) (fourthInlet Q 8)
    (tail2 (Q 9)) (tail1 (Q 9)) (tail0 (Q 9)) at h8
  rw [hw8,hz8,h7.next_last] at h8
  dsimp only [ThreeTailStep] at h8
  rw [←hp38] at h8
  rcases h8 with ⟨_,hq8,_,hpair8,hW9⟩
  change tail2 (Q 9)=(5+thirdInlet Q 8)%10+tail3 (Q 8)%10 at hW9
  dsimp only [TwoTailStep] at hpair8
  rcases hpair8 with ⟨_,_,_,_,hc8,_,_,_,_,_⟩
  have hmod8 : (5+thirdInlet Q 8)%10=5+thirdInlet Q 8 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod8,hp38] at hW9
  have hactual7 : (tail2 (Q 7)+thirdInlet Q 7)/10=1 := ha7
  exact ten_one_arithmetic (tail3 (Q 5)) (fourthInlet Q 5)
    (tail3 (Q 6)) (fourthInlet Q 6) (tail2 (Q 7)) (thirdInlet Q 7)
    (tail3 (Q 8)) (fourthInlet Q 8) (tail2 (Q 9)) (thirdInlet Q 9)
    (thirdOutlet Q 11) hv5 hq5 hv6 hq6 h7.inlet_bound hv8 hq8
    hone hV6 hW7 hactual7 hV8 hW9 hlate

#print axioms returning_phase5_ten_one_bounded_fourth_pins
end UniformCapLeftTailDynamics
