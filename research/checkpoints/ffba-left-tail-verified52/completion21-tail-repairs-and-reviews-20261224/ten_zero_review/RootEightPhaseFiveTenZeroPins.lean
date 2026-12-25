import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveNineTenLate

/-! Pull back the actual phase-nine restriction through the SAME moving rows. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal
open OpeningSixthContinuationInternal RootEightPhaseFiveArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem ten_zero_arithmetic
    (v5 q5 v6 q6 w7 c7 v8 q8 w9 c9 a10 : Nat)
    (hv5 : v5≤18) (hq5 : q5≤1) (hv6 : v6≤18) (hq6 : q6≤1)
    (hc7 : c7≤1) (hv8 : v8≤18) (hq8 : q8≤1)
    (hzero : (v5+q5)/10=0)
    (hV6 : v6=(v5+q5)%10+(v5+1)%10)
    (hW7 : w7=1+(v6+q6)/10+v6%10)
    (ha7 : (w7+c7)/10=0)
    (hV8 : v8=(w7+c7)%10+w7%10)
    (hW9 : w9=2+(v8+q8)/10+v8%10)
    (hlate : PhaseNineOtherArithmetic.SixPair w9 c9 a10) :
    ((v5=1 ∧ q5=0) ∨ (v5=5 ∧ q5=1)) ∧
    w7=4 ∧ c7=1 ∧ v8=9 ∧ q8=1 ∧ w9=12 ∧ c9=1 ∧ a10=0 := by
  have hc8 : (v8+q8)/10≤1 := by omega
  have hr8 : v8%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have hw9 : w9≤12 := by omega
  have hp : w9=12 ∧ c9=1 ∧ a10=0 := by
    unfold PhaseNineOtherArithmetic.SixPair at hlate
    omega
  have hv8nine : v8=9 ∧ q8=1 := by
    have he : 12=2+(v8+q8)/10+v8%10 := hp.1.symm.trans hW9
    by_cases hsmall : v8<10
    · have hm : v8%10=v8 := Nat.mod_eq_of_lt hsmall
      rw [hm] at he
      have hv : v8=9 := by omega
      rw [hv] at he
      exact ⟨hv,by omega⟩
    · have hq : (v8+q8)/10=1 := by omega
      have hm : v8%10=v8-10 := by omega
      rw [hq,hm] at he
      omega
  have hw7four : w7=4 ∧ c7=1 := by omega
  have hv6cases : v6=3 ∨ v6=12 := by
    have he : 4=1+(v6+q6)/10+v6%10 := hw7four.1.symm.trans hW7
    by_cases hsmall : v6<10
    · have hm : v6%10=v6 := Nat.mod_eq_of_lt hsmall
      rw [hm] at he
      have hv : v6≤3 := by omega
      have hq : (v6+q6)/10=0 := Nat.div_eq_of_lt (by omega)
      rw [hq] at he
      exact Or.inl (by omega)
    · have hq : (v6+q6)/10=1 := by omega
      have hm : v6%10=v6-10 := by omega
      rw [hq,hm] at he
      exact Or.inr (by omega)
  have hfirst : (v5=1 ∧ q5=0) ∨ (v5=5 ∧ q5=1) := by
    have hsmall : v5+q5<10 := by omega
    have hm : (v5+q5)%10=v5+q5 := Nat.mod_eq_of_lt hsmall
    have hv : v5≤8 := by
      by_cases hn : v5≤8
      · exact hn
      · have hv9 : v5=9 := by omega
        have hq0 : q5=0 := by omega
        have hv69 : v6=9 := by
          rw [hv9,hq0] at hV6
          exact hV6
        rcases hv6cases with h3 | h12 <;> omega
    have hm1 : (v5+1)%10=v5+1 := Nat.mod_eq_of_lt (by omega)
    rw [hm,hm1] at hV6
    rcases hv6cases with h3 | h12
    · rw [h3] at hV6
      exact Or.inl (by omega)
    · rw [h12] at hV6
      exact Or.inr (by omega)
  exact ⟨hfirst,hw7four.1,hw7four.2,hv8nine.1,hv8nine.2,hp.1,hp.2.1,hp.2.2⟩

theorem returning_phase5_ten_zero_prefix_pins
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length)
    (hz4 : tail1 (Q 4)=14) (hx4 : tail0 (Q 4)=14)
    (hw5 : tail2 (Q 5)=10) (hz5 : tail1 (Q 5)=9)
    (hx5 : tail0 (Q 5)=10) (hc5 : thirdInlet Q 5=0) :
    ((tail3 (Q 5)=1 ∧ fourthInlet Q 5=0) ∨
      (tail3 (Q 5)=5 ∧ fourthInlet Q 5=1)) ∧
    tail2 (Q 7)=4 ∧ thirdInlet Q 7=1 ∧
    tail3 (Q 8)=9 ∧ fourthInlet Q 8=1 ∧
    tail2 (Q 9)=12 ∧ thirdInlet Q 9=1 ∧ thirdOutlet Q 10=0 := by
  have hc := returning_phase5_nine_ten_late_cases Q h hw 1 (by decide)
    hz4 hx4 hw5 hz5 hx5
  have hu : tail2 (Q 6)=1 := by
    have hf := hc.1
    rw [hc5] at hf
    omega
  have hl : thirdOutlet Q 7=0 ∧
      PhaseNineOtherArithmetic.SixPair (tail2 (Q 9)) (thirdInlet Q 9)
        (thirdOutlet Q 10) := by
    have hh := hc.2.2
    unfold PhaseFiveNineTen.LateCases at hh
    rcases hh with h0 | h1 | h2
    · omega
    · obtain ⟨_,ha7,_,_,hp,_⟩ := h1
      exact ⟨ha7,hp⟩
    · omega
  have hg := returning_phase4_fourteen_phase5 Q h (by omega) hz4 hx4
  have ht : tail1 (Q 6)=0 ∧ tail0 (Q 7)=2 ∧ secondOutlet Q 7=0 := by
    have hh := hg.2
    rw [hz5] at hh
    simpa [PhaseFiveTuple,secondOutlet,thirdOutlet,thirdInlet] using hh
  obtain ⟨hz6,hx7,hb7⟩ := ht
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
  have hzero : (tail3 (Q 5)+fourthInlet Q 5)/10=0 := by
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
  rcases hthree5 with ⟨hv5,hq5,_,hpair5,_⟩
  dsimp only [TwoTailStep] at hpair5
  rcases hpair5 with ⟨_,_,_,_,_,_,_,_,hX6,_⟩
  have hx6 := hX6 rfl
  change tail0 (Q 6)=2 at hx6
  have hp36 := prefix3_exit (Q 6) (by have := hwidth 6 (by decide); omega)
    (tableFrame 6).lowIn
  change thirdInlet Q 6=(tail3 (Q 6)+fourthInlet Q 6)/10 at hp36
  have h6 := returning_three_tail 0 Q h hw 6 (by decide)
  change ThreeTailStep true false 2 (tail3 (Q 6)) (tail2 (Q 6))
    (tail1 (Q 6)) (tail0 (Q 6)) (fourthInlet Q 6)
    (tail2 (Q 7)) (tail1 (Q 7)) (tail0 (Q 7)) at h6
  rw [hu,hz6,hx6] at h6
  dsimp only [ThreeTailStep] at h6
  rw [←hp36] at h6
  rcases h6 with ⟨_,hq6,_,hpair6,hW7⟩
  change tail2 (Q 7)=(1+thirdInlet Q 6)%10+tail3 (Q 6)%10 at hW7
  dsimp only [TwoTailStep] at hpair6
  rcases hpair6 with ⟨_,_,_,_,hc6,_,_,_,_,hZ7⟩
  have hmod6 : (1+thirdInlet Q 6)%10=1+thirdInlet Q 6 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod6,hp36] at hW7
  have hquo6 : (1+thirdInlet Q 6)/10=0 := Nat.div_eq_of_lt (by omega)
  change tail1 (Q 7)=(0+(1+thirdInlet Q 6)/10)%10+1 at hZ7
  rw [hquo6] at hZ7
  have hz7 : tail1 (Q 7)=1 := by simpa using hZ7
  have h7 := phase7_values Q h hw (by rw [hx7]; decide)
  have hw8 : tail2 (Q 8)=2 := by
    have hh := h7.next_third
    rw [hz7,hl.1] at hh
    exact hh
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
  change tail2 (Q 9)=(2+thirdInlet Q 8)%10+tail3 (Q 8)%10 at hW9
  dsimp only [TwoTailStep] at hpair8
  rcases hpair8 with ⟨_,_,_,_,hc8,_,_,_,_,_⟩
  have hmod8 : (2+thirdInlet Q 8)%10=2+thirdInlet Q 8 :=
    Nat.mod_eq_of_lt (by omega)
  rw [hmod8,hp38] at hW9
  have ha7 := hl.1
  change (tail2 (Q 7)+thirdInlet Q 7)/10=0 at ha7
  exact ten_zero_arithmetic (tail3 (Q 5)) (fourthInlet Q 5)
    (tail3 (Q 6)) (fourthInlet Q 6) (tail2 (Q 7)) (thirdInlet Q 7)
    (tail3 (Q 8)) (fourthInlet Q 8) (tail2 (Q 9)) (thirdInlet Q 9)
    (thirdOutlet Q 10) hv5 hq5 hv6 hq6 h7.inlet_bound hv8 hq8
    hzero hV6 hW7 ha7 hV8 hW9 hl.2

#print axioms returning_phase5_ten_zero_prefix_pins
end UniformCapLeftTailDynamics
