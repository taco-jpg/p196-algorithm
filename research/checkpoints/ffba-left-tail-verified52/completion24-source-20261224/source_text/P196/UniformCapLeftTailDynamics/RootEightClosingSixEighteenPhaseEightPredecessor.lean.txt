import P196.UniformCapLeftTailDynamics.RootEightClosingSixEighteenPhaseNinePairs

/-! Retain the actual phase-eight fourth coefficient and its preceding
carry when pulling the phase-nine last-sixteen alternatives backward. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open OpeningSixthContinuationInternal RootEightPhaseFiveArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev PhaseEightSixteenPredecessor (b v k c d e : Nat) : Prop :=
  (b=0 ∧ c=0 ∧ (v=0 ∨ v=5 ∨ v=14) ∧ d=1 ∧ e=0) ∨
  (b=0 ∧ c=1 ∧ (v=2 ∨ v=3 ∨ v=11 ∨ v=12) ∧ e=1) ∨
  (b=1 ∧ c=0 ∧ (v=4 ∨ v=5 ∨ v=13 ∨ v=14) ∧ e=1) ∨
  (b=1 ∧ c=1 ∧ (v=8 ∨ v=9 ∨ v=17 ∨ v=18) ∧
    (v=9 → k=0) ∧ e=1)

private theorem phase8_sixteen_predecessor_finite :
    ∀ (b : Fin 2) (v : Fin 19) (k c d e : Fin 2),
      let w := (4+4*b.val+(v.val+k.val)/10)%10+v.val%10
      PhaseNineSixteenPairs b.val w c.val d.val e.val →
      PhaseEightSixteenPredecessor b.val v.val k.val c.val d.val e.val := by
  intro b v k c d e
  have hbCases : b.val=0 ∨ b.val=1 := by
    have hh := b.isLt
    omega
  have hvCases : v.val=0 ∨ v.val=1 ∨ v.val=2 ∨ v.val=3 ∨ v.val=4 ∨ v.val=5 ∨ v.val=6 ∨ v.val=7 ∨ v.val=8 ∨ v.val=9 ∨ v.val=10 ∨ v.val=11 ∨ v.val=12 ∨ v.val=13 ∨ v.val=14 ∨ v.val=15 ∨ v.val=16 ∨ v.val=17 ∨ v.val=18 := by
    have hh := v.isLt
    omega
  have hkCases : k.val=0 ∨ k.val=1 := by
    have hh := k.isLt
    omega
  have hcCases : c.val=0 ∨ c.val=1 := by
    have hh := c.isLt
    omega
  have hdCases : d.val=0 ∨ d.val=1 := by
    have hh := d.isLt
    omega
  have heCases : e.val=0 ∨ e.val=1 := by
    have hh := e.isLt
    omega
  rcases hbCases with hb|hb <;>
  rcases hvCases with hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv|hv <;>
  rcases hkCases with hk|hk <;>
  rcases hcCases with hc|hc <;>
  rcases hdCases with hd|hd <;>
  rcases heCases with he|he <;>
  simp_all [PhaseNineSixteenPairs,PhaseEightSixteenPredecessor]

private theorem phase8_sixteen_predecessor_numeric
    (b v k w c d e : Nat) (hb : b≤1) (hv : v≤18) (hk : k≤1)
    (hc : c≤1) (hd : d≤1) (he : e≤1)
    (hw : w=(4+4*b+(v+k)/10)%10+v%10)
    (hp : PhaseNineSixteenPairs b w c d e) :
    PhaseEightSixteenPredecessor b v k c d e := by
  subst w
  exact phase8_sixteen_predecessor_finite ⟨b,by omega⟩ ⟨v,by omega⟩
    ⟨k,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ ⟨e,by omega⟩ hp

theorem returning_phase8_sixteen_predecessor
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length) (b : Nat) (hb : b≤1)
    (hw8 : tail2 (Q 8)=4+4*b) (hz8 : tail1 (Q 8)=8)
    (hx8 : tail0 (Q 8)=8)
    (hp : PhaseNineSixteenPairs b (tail2 (Q 9)) (thirdInlet Q 9)
      (thirdInlet Q 10) (thirdOutlet Q 11)) :
    PhaseEightSixteenPredecessor b (tail3 (Q 8)) (fourthInlet Q 8)
      (thirdInlet Q 9) (thirdInlet Q 10) (thirdOutlet Q 11) := by
  have h8 := returning_three_tail 0 Q h hw 8 (by decide)
  change ThreeTailStep true false 8 (tail3 (Q 8)) (tail2 (Q 8))
    (tail1 (Q 8)) (tail0 (Q 8)) (fourthInlet Q 8)
    (tail2 (Q 9)) (tail1 (Q 9)) (tail0 (Q 9)) at h8
  rw [hw8,hz8,hx8] at h8
  dsimp only [ThreeTailStep] at h8
  rcases h8 with ⟨hv,hk,_,_,hW9⟩
  change tail2 (Q 9)=(4+4*b+(tail3 (Q 8)+fourthInlet Q 8)/10)%10+
    (tail3 (Q 8)+(4+4*b)/10)%10 at hW9
  have hq : (4+4*b)/10=0 := Nat.div_eq_of_lt (by omega)
  rw [hq,Nat.add_zero] at hW9
  have h9 := returning_left_two_tail 0 Q h (by omega) 9 (by decide)
  have h10 := returning_left_two_tail 0 Q h (by omega) 10 (by decide)
  have h11 := returning_left_two_tail 0 Q h (by omega) 11 (by decide)
  dsimp only [TwoTailStep] at h9 h10 h11
  have hc := h9.2.2.2.2.1
  have hd := h10.2.2.2.2.1
  have hw11 := h11.2.2.2.1
  have hk11 := h11.2.2.2.2.1
  change thirdInlet Q 11≤1 at hk11
  have he : thirdOutlet Q 11≤1 := by
    dsimp only [thirdOutlet]
    omega
  exact phase8_sixteen_predecessor_numeric b (tail3 (Q 8)) (fourthInlet Q 8)
    (tail2 (Q 9)) (thirdInlet Q 9) (thirdInlet Q 10) (thirdOutlet Q 11)
    hb hv hk hc hd he hW9 hp

theorem returning_left_root_eight_fifth_six_eighteen_phase8_predecessor
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P0 : List Nat) (hroot : Q 0=P0++[18,6,0,8,6,2]) :
    PhaseEightSixteenPredecessor (fourthInlet Q 3) (tail3 (Q 8))
      (fourthInlet Q 8) (thirdInlet Q 9) (thirdInlet Q 10)
      (thirdOutlet Q 11) := by
  obtain ⟨_,_,_,_,_,_,_,_,hb,_,hz5,_⟩ :=
    returning_left_root_eight_fifth_six_eighteen_opening Q h P0 hroot
  change fourthInlet Q 3≤1 at hb
  obtain ⟨_,_,_,_,_,hw8,_,_,_,_,_⟩ :=
    returning_left_root_eight_fifth_six_eighteen_late_ports Q h P0 hroot
  have hp := returning_left_root_eight_fifth_six_eighteen_phase9_pairs Q h P0 hroot
  have hw : 5≤(Q 0).length := by
    rw [hroot]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hroot8 : Q 0=(P0++[18,6,0])++[8,6,2] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨_,_,_,_,_,_,_,hz4,hx4,_⟩ :=
    returning_left_root_eight_opening_seed Q h (P0++[18,6,0]) hroot8
  have ht := (returning_phase4_fourteen_phase5 Q h (by omega) hz4 hx4).2
  change PhaseFiveTuple (tail1 (Q 5)) (tail1 (Q 6)) (tail0 (Q 7))
    (secondOutlet Q 7) at ht
  rw [hz5] at ht
  have hvalues : tail1 (Q 6)=2 ∧ tail0 (Q 7)=4 ∧ secondOutlet Q 7=0 := by
    simpa [PhaseFiveTuple,Prod.mk.injEq] using ht
  have h7 := phase7_values Q h hw (by omega)
  have hz8 := h7.next_second
  rw [hvalues.2.1,hvalues.2.2] at hz8
  change tail1 (Q 8)=8 at hz8
  exact returning_phase8_sixteen_predecessor Q h hw (fourthInlet Q 3)
    hb hw8 hz8 h7.next_last hp

theorem checked_left_root_eight_fifth_six_eighteen_phase8_predecessor
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (P0 : List Nat) (hroot : rowFn rows 0=P0++[18,6,0,8,6,2]) :
    PhaseEightSixteenPredecessor (fourthInlet (rowFn rows) 3)
      (tail3 (rowFn rows 8)) (fourthInlet (rowFn rows) 8)
      (thirdInlet (rowFn rows) 9) (thirdInlet (rowFn rows) 10)
      (thirdOutlet (rowFn rows) 11) :=
  returning_left_root_eight_fifth_six_eighteen_phase8_predecessor (rowFn rows)
    (returning_left_of_checked 0 rows h) P0 hroot

#print axioms returning_phase8_sixteen_predecessor
#print axioms returning_left_root_eight_fifth_six_eighteen_phase8_predecessor
#print axioms checked_left_root_eight_fifth_six_eighteen_phase8_predecessor
end UniformCapLeftTailDynamics
