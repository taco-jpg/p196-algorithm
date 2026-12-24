import P196.UniformCapLeftTailDynamics.OpeningSixthLateEdges
import P196.UniformCapLeftTailDynamics.OpeningSixthArithmetic

/-! The unchanged phase-four inward conclusion, composed from short actual
edge lemmas. The finite scalar certificates are reused without modification. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningSixthArithmetic
open OpeningSixthContinuationInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem returning_phase4_inward_domain (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hw : 5≤(Q 0).length)
    (hz4 : tail1 (Q 4)=9) (hx4 : tail0 (Q 4)=5)
    (hwlo : 10≤tail2 (Q 4)) (hwhi : tail2 (Q 4)≤12) :
    (tail2 (Q 4)=10 → tail3 (Q 4)=18) ∧
    (tail2 (Q 4)=11 → tail3 (Q 4)=7 ∨ tail3 (Q 4)=16) ∧
    (tail2 (Q 4)=12 → tail3 (Q 4)≠0 ∧ tail3 (Q 4)≠1 ∧ tail3 (Q 4)≠9) := by
  let v := tail3 (Q 4)
  let w := tail2 (Q 4)
  let j := w-10
  have hj : j≤2 := by dsimp only [j,w]; omega
  have hw4 : tail2 (Q 4)=j+10 := by dsimp only [j,w]; omega
  have hcases : (w=10 → j=0) ∧ (w=11 → j=1) ∧ (w=12 → j=2) := by
    dsimp only [j]
    omega
  have h4 := phase4_values Q h hw j hj hw4 hz4 hx4
  have h5 := phase5_values Q h hw j hj h4.next_second h4.next_last
  have hz6B : tail1 (Q 6)≤6 := by
    have he := h5.next_second
    have ha := h5.outlet_bound
    omega
  have h6 := phase6_values Q h hw hz6B h5.next_last
  have h7 := phase7_values Q h hw h6.next_last_bound
  have h8 := phase8_values Q h hw h7.next_last
  have hz7form : tail1 (Q 7)=
      2*j+1+thirdOutlet Q 5+thirdOutlet Q 6+tail2 (Q 6)%10 := by
    have he := h6.next_second
    rw [h5.next_second] at he
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using he
  have hz8form : tail1 (Q 8)=4*j+6+2*(thirdOutlet Q 5)+secondOutlet Q 7 := by
    have he := h7.next_second
    rw [h6.next_last,h5.next_second] at he
    omega
  change (w=10 → v=18) ∧ (w=11 → v=7 ∨ v=16) ∧
    (w=12 → v≠0 ∧ v≠1 ∧ v≠9)
  refine ⟨?_,?_,?_⟩
  · intro he
    have hj0 := hcases.1 he
    exact phase4_ten_fourth_eighteen v (fourthInlet Q 4)
      (tail2 (Q 5)) (thirdInlet Q 5) (tail2 (Q 6)) (thirdInlet Q 6)
      (tail1 (Q 7)) (thirdOutlet Q 7) (tail1 (Q 8)) (thirdOutlet Q 8)
      (tail0 (Q 9)) h4.fourth_bound h4.inlet_bound h5.inlet_bound h6.inlet_bound
      h7.outlet_bound h8.outlet_bound
      (by simpa only [hj0,Nat.zero_add] using h4.next_third)
      h5.next_third
      (by simpa [hj0,thirdOutlet] using hz7form)
      (by simpa [hj0,thirdOutlet,secondOutlet] using hz8form)
      h8.next_last h8.next_last_domain
  · intro he
    have hj1 := hcases.2.1 he
    exact phase4_eleven_fourth_domain v (fourthInlet Q 4)
      (tail2 (Q 5)) (thirdInlet Q 5) (tail2 (Q 6)) (thirdInlet Q 6)
      (tail1 (Q 7)) (thirdOutlet Q 7) (tail1 (Q 8)) (thirdOutlet Q 8)
      (tail0 (Q 9)) h4.fourth_bound h4.inlet_bound h5.inlet_bound h6.inlet_bound
      h7.outlet_bound h8.outlet_bound
      (by simpa only [hj1] using h4.next_third)
      h5.next_third
      (by simpa [hj1,thirdOutlet] using hz7form)
      (by simpa [hj1,thirdOutlet,secondOutlet] using hz8form)
      h8.next_last h8.next_last_domain
  · intro he
    have hj2 := hcases.2.2 he
    have hn : ¬ (v=0 ∨ v=1 ∨ v=9) := by
      intro hbad
      exact phase4_twelve_small_fourth_rejected v (fourthInlet Q 4)
        (tail2 (Q 5)) (thirdInlet Q 5) (secondOutlet Q 7)
        (tail1 (Q 8)) (thirdOutlet Q 8) (tail0 (Q 9))
        hbad h4.inlet_bound h5.inlet_bound h7.second_outlet_bound h8.outlet_bound
        (by simpa only [hj2] using h4.next_third)
        (by simpa [hj2,thirdOutlet] using hz8form)
        h8.next_last h8.next_last_domain
    exact ⟨fun he0 => hn (Or.inl he0),fun he1 => hn (Or.inr (Or.inl he1)),
      fun he9 => hn (Or.inr (Or.inr he9))⟩

#print axioms returning_phase4_inward_domain
end UniformCapLeftTailDynamics
