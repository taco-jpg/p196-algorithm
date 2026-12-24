import P196.UniformCapLeftTailDynamics.OpeningSixthLateEdges
import P196.UniformCapLeftTailDynamics.OpeningElevenFifthArithmetic

/-! The unchanged two-port conclusion, composed from short actual edge
lemmas. Every prefix port belongs to the original returning family. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningThirdInternal OpeningSixthInternal
open OpeningElevenFifthArithmetic OpeningSixthContinuationInternal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

private theorem late_actual_ports
    (k6 k7 k8 a9 w7 w8 z9 x10 : Nat)
    (hk6 : k6≤1) (hk7 : k7≤1) (hk8 : k8≤1) (ha9 : a9≤1)
    (hw7 : w7=(9+k6)%10+9)
    (hw8 : w8=6+2*k6+(w7+k7)/10)
    (hz9 : z9=(13+(w8+k8)/10)%10+(w8+1)%10)
    (hx10 : x10=(12+(z9+a9)/10)%10+3)
    (hd10 : x10=5 ∨ x10=14) : k6=1 ∧ k7=1 := by
  have hc6 : k6=0 ∨ k6=1 := by omega
  rcases hc6 with rfl|rfl
  · have h7 : w7=18 := by simpa using hw7
    have hA : (w7+k7)/10=1 := by omega
    have h8 : w8=7 := by omega
    have hB : (w8+k8)/10=0 := by omega
    have hz : z9=11 := by omega
    have hC : (z9+a9)/10=1 := by omega
    have hx : x10=6 := by omega
    omega
  · have h7 : w7=9 := by simpa using hw7
    have hc7 : k7=0 ∨ k7=1 := by omega
    rcases hc7 with rfl|rfl
    · have hA : (w7+0)/10=0 := by omega
      have h8 : w8=8 := by omega
      have hB : (w8+k8)/10=0 := by omega
      have hz : z9=12 := by omega
      have hC : (z9+a9)/10=1 := by omega
      have hx : x10=6 := by omega
      omega
    · exact ⟨rfl,rfl⟩

private theorem port_nine_bit_div (k : Nat) (hk : k≤1) :
    (9+k)/10=k := by omega

private theorem port_thirteen_bit_div (k : Nat) (hk : k≤1) :
    (13+k)/10=1 := by omega

private theorem port_thirteen_two_bit_div (k a : Nat) (hk : k≤1) (ha : a≤1) :
    (13+k+a)/10=1 := by omega

private theorem port_thirteen_two_bit_sum (k a : Nat) (hk : k≤1) (ha : a≤1) :
    (13+k+a)%10+(13+k)%10=6+2*k+a := by omega

private theorem port_phase4_third_nine (v d w5 : Nat)
    (hv : v=7 ∨ v=16) (hd : d≤1)
    (he : w5=1+(v+d)/10+(v+1)%10) : w5=9 := by
  rcases hv with rfl|rfl <;> omega

theorem returning_phase4_eleven_incompatible_ports
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (P : List Nat) (n v : Nat)
    (hrow : Q 4=P++[n,v,11,9,5]) (hv : v=7 ∨ v=16) :
    ∃ P6 P7 : List Nat,
      Q 6=P6++[9,9,4,11] ∧ exitCarry P6 0=1 ∧
      Q 7=P7++[9,14,6] ∧ exitCarry P7 0=1 := by
  have hw4 : 5≤(Q 4).length := by
    rw [hrow]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have hw : 5≤(Q 0).length := by
    rw [returning_left_constant_width 0 Q h 4 (by decide)] at hw4
    exact hw4
  have hwidth (t : Nat) (ht : t<228) : 5≤(Q t).length := by
    rw [returning_left_constant_width 0 Q h t ht]
    exact hw
  have htail : tail3 (Q 4)=v ∧ tail2 (Q 4)=11 ∧
      tail1 (Q 4)=9 ∧ tail0 (Q 4)=5 := by
    rw [hrow]
    simp [tail3,prefix3,tail0,tail1,tail2,
      List.getLastD_eq_getLast?,List.dropLast_append_cons]
  have h4 := phase4_values Q h hw 1 (by decide)
    htail.2.1 htail.2.2.1 htail.2.2.2
  have hw59 : tail2 (Q 5)=9 := port_phase4_third_nine
    (tail3 (Q 4)) (fourthInlet Q 4) (tail2 (Q 5))
    (by simpa only [htail.1] using hv) h4.inlet_bound h4.next_third
  have h5 := phase5_values Q h hw 1 (by decide) h4.next_second h4.next_last
  have ha5 : thirdOutlet Q 5=thirdInlet Q 5 := by
    dsimp only [thirdOutlet]
    rw [hw59]
    exact port_nine_bit_div _ h5.inlet_bound
  have hw6form : tail2 (Q 6)=(9+thirdInlet Q 5)%10+9 := by
    simpa only [hw59] using h5.next_third
  have hz6form : tail1 (Q 6)=3+thirdInlet Q 5 := by
    have he := h5.next_second
    rw [ha5] at he
    omega
  have hz6B : tail1 (Q 6)≤6 := by
    have hb := h5.inlet_bound
    omega
  have h6 := phase6_values Q h hw hz6B h5.next_last
  have h7 := phase7_values Q h hw h6.next_last_bound
  have h8 := phase8_values Q h hw h7.next_last
  have hz7form : tail1 (Q 7)=
      3+thirdInlet Q 5+thirdOutlet Q 6+tail2 (Q 6)%10 := by
    simpa only [hz6form] using h6.next_second
  have hx7form : tail0 (Q 7)=5+thirdInlet Q 5 := by
    have he := h6.next_last
    rw [hz6form] at he
    omega
  have hz8form : tail1 (Q 8)=10+2*(thirdInlet Q 5)+secondOutlet Q 7 := by
    have he := h7.next_second
    rw [hx7form] at he
    omega
  have hk51 := third_inlet_one (thirdInlet Q 5) (thirdInlet Q 6)
    (thirdOutlet Q 7) (thirdOutlet Q 8) (tail2 (Q 6))
    (tail1 (Q 7)) (tail1 (Q 8)) (tail0 (Q 9))
    h5.inlet_bound h6.inlet_bound h7.outlet_bound h8.outlet_bound
    hw6form hz7form hz8form h8.next_last h8.next_last_domain
  have hw69 : tail2 (Q 6)=9 := by
    rw [hk51] at hw6form
    exact hw6form
  have hz7exact : tail1 (Q 7)=13+thirdInlet Q 6 := by
    have he := hz7form
    simp only [thirdOutlet,hw69,hk51] at he
    rw [port_nine_bit_div _ h6.inlet_bound] at he
    omega
  have hx76 : tail0 (Q 7)=6 := by
    simpa only [hk51] using hx7form
  have hb7 : secondOutlet Q 7=1 := by
    dsimp only [secondOutlet]
    rw [hz7exact]
    exact port_thirteen_two_bit_div _ _ h6.inlet_bound h7.outlet_bound
  have hz813 : tail1 (Q 8)=13 := by
    simpa only [hx76,hb7] using h7.next_second
  have hb8 : secondOutlet Q 8=1 := by
    dsimp only [secondOutlet]
    rw [hz813]
    exact port_thirteen_bit_div _ h8.outlet_bound
  have hx912 : tail0 (Q 9)=12 := by
    simpa only [hb8,hz813] using h8.next_last
  have hw7form : tail2 (Q 7)=(9+thirdInlet Q 6)%10+tail3 (Q 6)%10 := by
    simpa only [hw69] using h6.next_third
  have hw8exact : tail2 (Q 8)=6+2*(thirdInlet Q 6)+thirdOutlet Q 7 := by
    have he := h7.next_third
    rw [hz7exact,port_thirteen_two_bit_sum _ _ h6.inlet_bound h7.outlet_bound] at he
    exact he
  have hz9 : tail1 (Q 9)=(13+thirdOutlet Q 8)%10+(tail2 (Q 8)+1)%10 := by
    simpa only [hz813] using h8.next_second
  have h9 := phase9_values Q h hw hx912
  have hv69 := late_fourth_nine (tail3 (Q 6)) (thirdInlet Q 6)
    (thirdInlet Q 7) (thirdInlet Q 8) (thirdOutlet Q 9)
    (tail2 (Q 7)) (tail2 (Q 8)) (tail1 (Q 9)) (tail0 (Q 10))
    h5.next_fourth_bound h6.next_third_bound h6.inlet_bound h7.inlet_bound
    h8.inlet_bound h9.outlet_bound hw7form hw8exact hz9 h9.next_last h9.next_last_domain
  have hports := late_actual_ports (thirdInlet Q 6) (thirdInlet Q 7)
    (thirdInlet Q 8) (thirdOutlet Q 9)
    (tail2 (Q 7)) (tail2 (Q 8)) (tail1 (Q 9)) (tail0 (Q 10))
    h6.inlet_bound h7.inlet_bound h8.inlet_bound h9.outlet_bound
    (by simpa only [hv69] using hw7form)
    hw8exact hz9 h9.next_last h9.next_last_domain
  have hw79 : tail2 (Q 7)=9 := by
    simpa only [hports.1,hv69] using hw7form
  have hz64 : tail1 (Q 6)=4 := by
    simpa only [hk51] using hz6form
  have hz714 : tail1 (Q 7)=14 := by
    simpa only [hports.1] using hz7exact
  have hs6 := split_four (Q 6) (Nat.le_trans (by decide : 4≤5) (hwidth 6 (by decide)))
  rw [hv69,hw69,hz64,h5.next_last] at hs6
  have hs7 := opening_split_three (Q 7)
    (Nat.le_trans (by decide : 3≤5) (hwidth 7 (by decide)))
  rw [hw79,hz714,hx76] at hs7
  have hin6 : exitCarry (prefix4 (Q 6)) 0=1 := by
    change fourthInlet Q 6=1
    have he := h6.inlet_eq
    rw [hports.1,hv69,port_nine_bit_div _ h6.prefix_bound] at he
    exact he.symm
  exact ⟨prefix4 (Q 6),prefix3 (Q 7),hs6,hin6,hs7,hports.2⟩

#print axioms returning_phase4_eleven_incompatible_ports
end UniformCapLeftTailDynamics
