import P196.UniformCapLeftTailDynamics.RootEightPhaseNineLate

/-! A same-return phase-five fourth-cell obstruction.
Only accepted physical tail projections and the accepted phase-nine
small-second domain are reused; no late scalar table is repeated. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open N76UniformLeftTemporal N76UniformLeftTailTemporal
open UniformCapLeftTailTriples OpeningSixthInternal OpeningThirdInternal
open OpeningSixthContinuationInternal RootEightPhaseFourSixArithmetic
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem sixth_third_choices (v b w : Nat)
    (hv : v=9 ∨ v=10) (hb : b≤1)
    (he : w=((v+b)/10)%10+v%10) :
    w=1 ∨ w=9 ∨ w=10 := by
  rcases hv with rfl|rfl <;> omega

private theorem seventh_fourth_choices (w a v : Nat)
    (hw : w=1 ∨ w=9 ∨ w=10) (ha : a≤1)
    (hzero : (w+a)/10=0)
    (he : v=(w+a)%10+w%10) :
    v=2 ∨ v=3 ∨ v=18 := by
  rcases hw with rfl|rfl|rfl <;> omega

private theorem eighth_third_choices (v b w : Nat)
    (hv : v=2 ∨ v=3 ∨ v=18) (hb : b≤1)
    (he : w=((v+b)/10)%10+v%10) :
    w=2 ∨ w=3 ∨ w=9 := by
  rcases hv with rfl|rfl|rfl <;> omega

private theorem fourteen_nine_phase5
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length)
    (hv5 : tail3 (Q 5)=14) (hw5 : tail2 (Q 5)=9)
    (hz5 : tail1 (Q 5)=9) (hx5 : tail0 (Q 5)=10) :
    (tail3 (Q 6)=9 ∨ tail3 (Q 6)=10) ∧
    tail2 (Q 6)=0 ∧ tail1 (Q 6)=0 ∧ tail0 (Q 6)=2 := by
  have hQ5 : 5≤(Q 5).length := by
    rw [returning_left_constant_width 0 Q h 5 (by decide)]
    exact hw
  have hf := returning_four_tail 0 Q h hw 5 (by decide)
  change FourTailStep false false 10 (tail4 (Q 5)) (tail3 (Q 5))
    (tail2 (Q 5)) (tail1 (Q 5)) (tail0 (Q 5))
    (exitCarry (prefix5 (Q 5)) (tableFrame 5).lowIn)
    (tail3 (Q 6)) (tail2 (Q 6)) (tail1 (Q 6)) (tail0 (Q 6)) at hf
  rw [hv5,hw5,hz5,hx5] at hf
  dsimp only [FourTailStep] at hf
  rw [←prefix4_exit (Q 5) hQ5 (tableFrame 5).lowIn] at hf
  rcases hf with ⟨_,_,_,hs,hv6⟩
  dsimp only [ThreeTailStep] at hs
  rcases hs with ⟨_,hb,_,hp,hw6⟩
  change fourthInlet Q 5≤1 at hb
  change tail3 (Q 6)=(14+fourthInlet Q 5)%10+5 at hv6
  have hv6cases : tail3 (Q 6)=9 ∨ tail3 (Q 6)=10 := by omega
  have hq : (14+fourthInlet Q 5)/10=1 := by omega
  change tail2 (Q 6)=(9+(14+fourthInlet Q 5)/10)%10+0 at hw6
  rw [hq] at hw6
  change tail2 (Q 6)=0 at hw6
  change TwoTailStep false false 10 9 10 9
    ((14+fourthInlet Q 5)/10) (tail1 (Q 6)) (tail0 (Q 6)) at hp
  rw [hq] at hp
  dsimp only [TwoTailStep] at hp
  rcases hp with ⟨_,_,_,_,_,_,_,_,hx6,hz6⟩
  have hx6' := hx6 rfl
  change tail0 (Q 6)=2 at hx6'
  change tail1 (Q 6)=0 at hz6
  exact ⟨hv6cases,hw6,hz6,hx6'⟩

private theorem fourteen_nine_phase6
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length)
    (hv6 : tail3 (Q 6)=9 ∨ tail3 (Q 6)=10)
    (hw6 : tail2 (Q 6)=0) (hz6 : tail1 (Q 6)=0)
    (hx6 : tail0 (Q 6)=2) :
    (tail2 (Q 7)=1 ∨ tail2 (Q 7)=9 ∨ tail2 (Q 7)=10) ∧
    tail1 (Q 7)=0 ∧ tail0 (Q 7)=2 := by
  have hs := returning_three_tail 0 Q h hw 6 (by decide)
  change ThreeTailStep true false 2 (tail3 (Q 6)) (tail2 (Q 6))
    (tail1 (Q 6)) (tail0 (Q 6)) (fourthInlet Q 6)
    (tail2 (Q 7)) (tail1 (Q 7)) (tail0 (Q 7)) at hs
  rw [hw6,hz6,hx6] at hs
  dsimp only [ThreeTailStep] at hs
  rcases hs with ⟨hv,hb,_,hp,hw7⟩
  have hk : (tail3 (Q 6)+fourthInlet Q 6)/10≤1 := by omega
  have ha : (0+(tail3 (Q 6)+fourthInlet Q 6)/10)/10=0 :=
    Nat.div_eq_of_lt (by omega)
  change tail2 (Q 7)=
    (0+(tail3 (Q 6)+fourthInlet Q 6)/10)%10+(tail3 (Q 6)+0)%10 at hw7
  rw [Nat.zero_add,Nat.add_zero] at hw7
  have hw7cases := sixth_third_choices (tail3 (Q 6)) (fourthInlet Q 6)
    (tail2 (Q 7)) hv6 hb hw7
  dsimp only [TwoTailStep] at hp
  rcases hp with ⟨_,_,_,_,_,_,_,_,hx7,hz7⟩
  have hx7' := hx7 rfl
  change tail0 (Q 7)=
    (2+(0+(0+(tail3 (Q 6)+fourthInlet Q 6)/10)/10)/10)%10+0 at hx7'
  change tail1 (Q 7)=
    (0+(0+(tail3 (Q 6)+fourthInlet Q 6)/10)/10)%10+0 at hz7
  rw [ha] at hx7' hz7
  change tail0 (Q 7)=2 at hx7'
  change tail1 (Q 7)=0 at hz7
  exact ⟨hw7cases,hz7,hx7'⟩

theorem returning_phase5_fourteen_nine_rejected
    (Q : Nat → List Nat) (h : ReturningLeftCap 0 Q)
    (hw : 5≤(Q 0).length) (P : List Nat)
    (hrow : Q 5=P++[14,9,9,10]) : False := by
  have hs5 : prefix3 (Q 5)=P++[14] ∧ tail2 (Q 5)=9 ∧
      tail1 (Q 5)=9 ∧ tail0 (Q 5)=10 := by
    have hcat : Q 5=(P++[14])++[9,9,10] :=
      hrow.trans (List.append_assoc P [14] [9,9,10]).symm
    rw [hcat]
    exact opening_append_tails (P++[14]) 9 9 10
  have hv5 : tail3 (Q 5)=14 := by
    dsimp only [tail3]
    rw [hs5.1,List.getLastD_concat]
  obtain ⟨hv6,hw6,hz6,hx6⟩ := fourteen_nine_phase5 Q h hw
    hv5 hs5.2.1 hs5.2.2.1 hs5.2.2.2
  obtain ⟨hw7,hz7,hx7⟩ := fourteen_nine_phase6 Q h hw hv6 hw6 hz6 hx6
  have h7 := phase7_values Q h hw (by rw [hx7]; decide)
  have ha7bound := h7.outlet_bound
  have hk7bound := h7.inlet_bound
  have hb7zero : secondOutlet Q 7=0 := by
    dsimp only [secondOutlet]
    rw [hz7]
    exact Nat.div_eq_of_lt (by omega)
  have hz8 := h7.next_second
  rw [hx7,hb7zero] at hz8
  change tail1 (Q 8)=4 at hz8
  have hw8 := h7.next_third
  rw [hz7] at hw8
  change tail2 (Q 8)=(0+thirdOutlet Q 7)%10+0 at hw8
  have hm7 : thirdOutlet Q 7%10=thirdOutlet Q 7 :=
    Nat.mod_eq_of_lt (by omega)
  rw [Nat.zero_add,Nat.add_zero,hm7] at hw8
  have hx8 := h7.next_last
  have h8 := phase8_values Q h hw hx8
  have hk8bound := h8.inlet_bound
  have ha8zero : thirdOutlet Q 8=0 := by
    dsimp only [thirdOutlet]
    rw [hw8]
    exact Nat.div_eq_of_lt (by omega)
  have hb8zero : secondOutlet Q 8=0 := by
    simp [secondOutlet,hz8,ha8zero]
  have hz9 := h8.next_second
  rw [hz8,ha8zero,hw8] at hz9
  change tail1 (Q 9)=4+(thirdOutlet Q 7+0)%10 at hz9
  rw [Nat.add_zero,hm7] at hz9
  have hx9 := h8.next_last
  rw [hz8,hb8zero] at hx9
  change tail0 (Q 9)=12 at hx9
  have hLate := returning_phase9_small_second_pair Q h hw
    (by omega) (by omega) hx9
  have hz9four := hLate.1
  have ha7zero : thirdOutlet Q 7=0 := by omega
  have hw8zero : tail2 (Q 8)=0 := by simpa only [ha7zero] using hw8
  have hQ7 : 5≤(Q 7).length := by
    rw [returning_left_constant_width 0 Q h 7 (by decide)]
    exact hw
  have hf7 := returning_four_tail 0 Q h hw 7 (by decide)
  change FourTailStep false true 4 (tail4 (Q 7)) (tail3 (Q 7))
    (tail2 (Q 7)) (tail1 (Q 7)) (tail0 (Q 7))
    (exitCarry (prefix5 (Q 7)) (tableFrame 7).lowIn)
    (tail3 (Q 8)) (tail2 (Q 8)) (tail1 (Q 8)) (tail0 (Q 8)) at hf7
  rw [hz7,hx7] at hf7
  dsimp only [FourTailStep] at hf7
  rw [←prefix4_exit (Q 7) hQ7 (tableFrame 7).lowIn,
    ←prefix3_exit (Q 7) (by omega) (tableFrame 7).lowIn] at hf7
  have hv8 := hf7.2.2.2.2
  change tail3 (Q 8)=(tail2 (Q 7)+thirdInlet Q 7)%10+
    (tail2 (Q 7)+0)%10 at hv8
  rw [Nat.add_zero] at hv8
  have hq7 : (tail2 (Q 7)+thirdInlet Q 7)/10=0 := ha7zero
  have hv8cases := seventh_fourth_choices (tail2 (Q 7)) (thirdInlet Q 7)
    (tail3 (Q 8)) hw7 hk7bound hq7 hv8
  have hs8 := returning_three_tail 0 Q h hw 8 (by decide)
  change ThreeTailStep true false 8 (tail3 (Q 8)) (tail2 (Q 8))
    (tail1 (Q 8)) (tail0 (Q 8)) (fourthInlet Q 8)
    (tail2 (Q 9)) (tail1 (Q 9)) (tail0 (Q 9)) at hs8
  rw [hw8zero,hz8,hx8] at hs8
  dsimp only [ThreeTailStep] at hs8
  rcases hs8 with ⟨_,hb8,_,_,hw9⟩
  change tail2 (Q 9)=(0+(tail3 (Q 8)+fourthInlet Q 8)/10)%10+
    (tail3 (Q 8)+0)%10 at hw9
  rw [Nat.zero_add,Nat.add_zero] at hw9
  have hw9cases := eighth_third_choices (tail3 (Q 8)) (fourthInlet Q 8)
    (tail2 (Q 9)) hv8cases hb8 hw9
  have hpair := hLate.2.2.2
  simp only [LatePair] at hpair
  omega

theorem checked_phase5_fourteen_nine_rejected
    (rows : List (List Nat)) (h : leftRowsB 0 rows=true)
    (hw : 5≤(rowFn rows 0).length) (P : List Nat)
    (hrow : rowFn rows 5=P++[14,9,9,10]) : False :=
  returning_phase5_fourteen_nine_rejected (rowFn rows)
    (returning_left_of_checked 0 rows h) hw P hrow

#print axioms returning_phase5_fourteen_nine_rejected
#print axioms checked_phase5_fourteen_nine_rejected
end UniformCapLeftTailDynamics
