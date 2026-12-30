import Lean
import P196.W20ScalarT240.Terminal57FiveElevenSixNineClosedActual
import P196.W20ScalarT240.Terminal57FiveElevenOneClosedActual
import P196.W20ScalarT240.ShiftedColumnTrap
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal57FiveElevenFourteenClosed
open ColumnNormalization Terminal76Boundary Terminal57FiveFourteenNineClosed
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private abbrev actual_edge := p196ElevenIncomingEdge
private abbrev take_value := p196ElevenIncomingValue
private abbrev take_succ_getD := p196ElevenIncomingExtend

elab "p196FiveElevenShiftedCell" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.ShiftedColumnTrap
    `W20ScalarT240.ShiftedColumnTrap.shifted_cell)
private abbrev shifted_cell := p196FiveElevenShiftedCell

elab "p196FiveElevenOrdinaryCell" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.ShiftedColumnTrap
    `W20ScalarT240.ShiftedColumnTrap.nonmoving_cell)
private abbrev nonmoving_cell := p196FiveElevenOrdinaryCell

elab "p196FiveElevenMovingCell" : term => do
  return Lean.mkConst (Lean.mkPrivateNameCore
    `P196.W20ScalarT240.MovingColumnTrap
    `W20ScalarT240.MovingColumnTrap.moving_cell)
private abbrev moving_cell := p196FiveElevenMovingCell

private theorem phase_edge
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤64) :
    edgeB width (base+s) (rows.getD (base+s) [])
      (rows.getD (base+(s+1)) [])=true := by
  have ht : base+s<240 := by omega
  have hn : base+s+1<240 := by omega
  have he := actual_edge width rows hc (base+s) ht
  rw [Nat.mod_eq_of_lt hn] at he
  simpa only [Nat.add_assoc] using he

/-- Only the fourth55=14 alternative of the original eleven57 caller is
excluded. Its complete incoming54 and Root return histories are retained. -/
theorem caps_phase57_five_eleven_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (heleven : (rows.getD (base+57) []).getD 3 0=11)
    (hfourteen : (rows.getD (base+55) []).getD 3 0=14) : False := by
  obtain ⟨m,y,z,a55,b56,prior⟩ :=
    Terminal57FiveElevenOneClosed.caps_phase57_five_eleven_refined_profile
      width rows hc base hb hfive heleven
  have m14 : m.val=14 := prior.prior.mval.trans hfourteen
  have selected := prior.remaining
  have values : y.val=10 ∧ z.val=5 ∧ a55.val=1 := by omega
  have q55 : (rows.getD (base+55) []).take 6=[7,6,7,14,10,5] := by
    simpa only [m14,values.1,values.2.1] using prior.prior.q55
  have high55six : highCarryAt (rows.getD (base+55) [])
      (scalarCarry (base+55)) 6=1 := prior.prior.acut.symm.trans values.2.2
  have q56step : (rows.getD (base+56) []).take 6=
      (step 55 [7,6,7,14,10,5] 1).take 6 := by
    simpa only [Terminal57FiveElevenIncoming.row56,m14,values.1,values.2.1,
      values.2.2] using prior.prior.q56
  have q56 : (rows.getD (base+56) []).take 6=[14,12,15,9,1,12] :=
    q56step.trans source56_literal
  have sixth55 : (rows.getD (base+55) []).getD 5 0=5 :=
    take_value _ _ 6 5 (by decide) q55
  have fifth56 : (rows.getD (base+56) []).getD 4 0=1 :=
    take_value _ _ 6 4 (by decide) q56
  have sixth56 : (rows.getD (base+56) []).getD 5 0=12 :=
    take_value _ _ 6 5 (by decide) q56
  have hw6 := Terminal55SevenFifth.caps_phase57_five_width_six
    width rows hc base hb hfive
  have edge55 := phase_edge width rows hc base hb 55 (by decide)
  have ports55 := edge_ports width (base+55) _ _ edge55
  have i55five : 5<(rows.getD (base+55) []).length := by rw [ports55.1]; omega
  have low55six : lowCarryAt (rows.getD (base+55) [])
      (leftLow (base+55) (cut (base+55))) 6=0 := by
    have bound := ports55.2.2.2.1 5
    have link := lowCarryAt_succ (rows.getD (base+55) [])
      (leftLow (base+55) (cut (base+55))) 5 i55five
    rw [sixth55] at link
    omega
  have hw7 : 7≤width := by
    by_cases h6 : width=6
    · have ends :
          lowCarryAt (rows.getD (base+55) [])
            (leftLow (base+55) (cut (base+55))) width=
          highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) width :=
        ports55.2.2.2.2.2.2.1.trans ports55.2.2.2.2.2.2.2.2.symm
      rw [h6,low55six,high55six] at ends
      omega
    · omega
  have i55six : 6<(rows.getD (base+55) []).length := by rw [ports55.1]; omega
  obtain ⟨j,x54,p54,y54,a54,incoming⟩ := prior.earlier54
  have fourth55image : (image55 j x54.val p54.val y54.val a54.val).getD 3 0=14 :=
    (take_value _ _ 6 3 (by decide) incoming.q55).symm.trans
      (take_value _ _ 6 3 (by decide) q55)
  have fifth55image : (image55 j x54.val p54.val y54.val a54.val).getD 4 0=10 :=
    (take_value _ _ 6 4 (by decide) incoming.q55).symm.trans
      (take_value _ _ 6 4 (by decide) q55)
  have sixth55image : (image55 j x54.val p54.val y54.val a54.val).getD 5 0=5 :=
    (take_value _ _ 6 5 (by decide) incoming.q55).symm.trans
      (take_value _ _ 6 5 (by decide) q55)
  have incoming_values := incoming_five j x54.val p54.val y54.val a54.val
    (Nat.le_of_lt_succ x54.isLt) (Nat.le_of_lt_succ p54.isLt)
    (Nat.le_of_lt_succ y54.isLt) (Nat.le_of_lt_succ a54.isLt)
    fourth55image fifth55image sixth55image
  have edge54 := phase_edge width rows hc base hb 54 (by decide)
  have ports54 := edge_ports width (base+54) _ _ edge54
  have i54five : 5<(rows.getD (base+54) []).length := by rw [ports54.1]; omega
  have i54six : 6<(rows.getD (base+54) []).length := by rw [ports54.1]; omega
  have reflected54 : highDigitAt (rows.getD (base+54) [])
      (scalarCarry (base+54)) 5=(y54.val+a54.val)%10 := by
    rw [highDigitAt_eq _ _ 5 i54five,←incoming.yval,←incoming.acut]
  have incoming_cell := shifted_cell width (base+54)
    (rows.getD (base+54) []) (rows.getD (base+55) []) edge54
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    6 (by decide) (by omega)
  change (rows.getD (base+55) []).getD 6 0=
    lowDigitAt (rows.getD (base+54) []) (leftLow (base+54) (cut (base+54))) 6+
      highDigitAt (rows.getD (base+54) []) (scalarCarry (base+54)) 5 at incoming_cell
  rw [reflected54] at incoming_cell
  have lowDigit54_bound : lowDigitAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 6≤9 := by
    have bound := lowDigitAt_lt_ten (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 6 i54six
    omega
  have reflected_bound := reflected_upper y54.val a54.val
    incoming_values.2 (Nat.le_of_lt_succ a54.isLt)
  have seventh55_bound : (rows.getD (base+55) []).getD 6 0≤13 := by omega
  have edge56 := phase_edge width rows hc base hb 56 (by decide)
  have ports56 := edge_ports width (base+56) _ _ edge56
  have i56four : 4<(rows.getD (base+56) []).length := by rw [ports56.1]; omega
  have i56five : 5<(rows.getD (base+56) []).length := by rw [ports56.1]; omega
  have i56six : 6<(rows.getD (base+56) []).length := by rw [ports56.1]; omega
  have low56five : lowCarryAt (rows.getD (base+56) [])
      (leftLow (base+56) (cut (base+56))) 5=0 := by
    have bound := ports56.2.2.2.1 4
    have link := lowCarryAt_succ (rows.getD (base+56) [])
      (leftLow (base+56) (cut (base+56))) 4 i56four
    rw [fifth56] at link
    omega
  have low56six : lowCarryAt (rows.getD (base+56) [])
      (leftLow (base+56) (cut (base+56))) 6=1 := by
    calc
      _ = ((rows.getD (base+56) []).getD 5 0+
          lowCarryAt (rows.getD (base+56) [])
            (leftLow (base+56) (cut (base+56))) 5)/10 :=
        lowCarryAt_succ _ _ 5 i56five
      _ = 1 := by rw [sixth56,low56five]
  have image55 := nonmoving_cell width (base+55)
    (rows.getD (base+55) []) (rows.getD (base+56) []) edge55
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    6 (by omega)
  rw [lowDigitAt_eq _ _ 6 i55six,highDigitAt_eq _ _ 6 i55six,
    low55six,Nat.add_zero] at image55
  have recurrence56 := highCarryAt_eq (rows.getD (base+56) [])
    (scalarCarry (base+56)) 6 i56six
  have image56 := moving_cell width (base+56)
    (rows.getD (base+56) []) (rows.getD (base+57) []) edge56
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    5 (by omega)
  change (rows.getD (base+57) []).getD 5 0=
    lowDigitAt (rows.getD (base+56) []) (leftLow (base+56) (cut (base+56))) 6+
      highDigitAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5 at image56
  rw [lowDigitAt_eq _ _ 6 i56six,highDigitAt_eq _ _ 5 i56five,
    low56six,sixth56,recurrence56] at image56
  have edge57 := phase_edge width rows hc base hb 57 (by decide)
  have ports57 := edge_ports width (base+57) _ _ edge57
  have i57five : 5<(rows.getD (base+57) []).length := by rw [ports57.1]; omega
  have source_link := highCarryAt_eq (rows.getD (base+55) [])
    (scalarCarry (base+55)) 6 i55six
  rw [high55six] at source_link
  have target_link := highCarryAt_eq (rows.getD (base+57) [])
    (scalarCarry (base+57)) 5 i57five
  rw [prior.prior.cut57_five] at target_link
  have bound55seven := ports55.2.2.2.2.1 7
  have bound56seven := ports56.2.2.2.2.1 7
  have bound57six := ports57.2.2.2.2.1 6
  have seventh55 : (rows.getD (base+55) []).getD 6 0=13 :=
    seventh_forced _ _ _ _ _ _ seventh55_bound bound55seven bound56seven bound57six
      source_link.symm image55 image56 target_link.symm
  have saturated := incoming_saturation y54.val a54.val
    (lowDigitAt (rows.getD (base+54) []) (leftLow (base+54) (cut (base+54))) 6)
    incoming_values.2 (Nat.le_of_lt_succ a54.isLt) lowDigit54_bound
    (by simpa only [seventh55] using incoming_cell)
  have sixth54 : (rows.getD (base+54) []).getD 5 0=3 :=
    incoming.yval.symm.trans saturated.1
  have high54six : highCarryAt (rows.getD (base+54) [])
      (scalarCarry (base+54)) 6=1 := incoming.acut.symm.trans saturated.2.1
  have low54six : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 6=0 := by
    have bound := ports54.2.2.2.1 5
    have link := lowCarryAt_succ (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 5 i54five
    rw [sixth54] at link
    omega
  have extension54 : (rows.getD (base+54) []).take 7=
      source54 j x54.val p54.val y54.val ++ [(rows.getD (base+54) []).getD 6 0] := by
    calc
      _ = (rows.getD (base+54) []).take 6 ++ [(rows.getD (base+54) []).getD 6 0] :=
        take_succ_getD _ 6 i54six
      _ = _ := congrArg (fun q : List Nat => q ++ [(rows.getD (base+54) []).getD 6 0]) incoming.q54
  have bound54seven : (rows.getD (base+54) []).getD 6 0≤18 :=
    ports54.2.2.1 _ (List.mem_of_mem_take (by rw [extension54]; simp))
  have digit54 := lowDigitAt_eq (rows.getD (base+54) [])
    (leftLow (base+54) (cut (base+54))) 6 i54six
  rw [low54six,Nat.add_zero] at digit54
  have mod54 : (rows.getD (base+54) []).getD 6 0%10=9 :=
    digit54.symm.trans saturated.2.2
  have seventh54 : (rows.getD (base+54) []).getD 6 0=9 := by omega
  have link54 := highCarryAt_eq (rows.getD (base+54) [])
    (scalarCarry (base+54)) 6 i54six
  rw [seventh54,high54six] at link54
  have high54seven : highCarryAt (rows.getD (base+54) [])
      (scalarCarry (base+54)) 7=1 := by
    have bound := ports54.2.2.2.2.1 7
    omega
  have low54seven : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 7=0 := by
    calc
      _ = ((rows.getD (base+54) []).getD 6 0+
          lowCarryAt (rows.getD (base+54) [])
            (leftLow (base+54) (cut (base+54))) 6)/10 :=
        lowCarryAt_succ _ _ 6 i54six
      _ = 0 := by rw [seventh54,low54six]
  have previous54 : highDigitAt (rows.getD (base+54) [])
      (scalarCarry (base+54)) 6=0 := by
    calc
      _ = ((rows.getD (base+54) []).getD 6 0+
          highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 7)%10 :=
        highDigitAt_eq _ _ 6 i54six
      _ = 0 := by rw [seventh54,high54seven]
  have high55seven : highCarryAt (rows.getD (base+55) [])
      (scalarCarry (base+55)) 7=0 := by
    by_cases zero : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=0
    · exact zero
    · have one : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=1 := by omega
      have before : base+54-1=base+53 := by omega
      have next : (base+54+1)%240=base+55 := by omega
      exact False.elim (ShiftedColumnTrap.shifted_no_trap width (base+54)
        (rows.getD (base+53) []) (rows.getD (base+54) []) (rows.getD (base+55) [])
        (by simpa only [before] using phase_edge width rows hc base hb 53 (by decide))
        edge54
        (by rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        7 (by decide) hw7 low54seven high54seven
        (by simpa only [next] using one) previous54)
  have seventh56 : (rows.getD (base+56) []).getD 6 0=6 := by
    simpa only [seventh55,high55seven,Nat.reduceAdd,Nat.reduceMod] using image55
  have sixth57 : (rows.getD (base+57) []).getD 5 0=9 := by
    have quotient : (6+highCarryAt (rows.getD (base+56) [])
        (scalarCarry (base+56)) 7)/10=0 := by omega
    have h := image56
    rw [seventh56] at h
    simpa only [quotient,Nat.reduceAdd,Nat.reduceMod] using h
  have entry57 : (rows.getD (base+57) []).take 6=[8,9,5,11,4,9] := by
    calc
      _ = (rows.getD (base+57) []).take 5 ++ [(rows.getD (base+57) []).getD 5 0] :=
        take_succ_getD _ 5 i57five
      _ = _ := by rw [prior.prior.q57,sixth57]
  exact caps_phase57_five_eleven_six_nine_excluded width rows hc base hb entry57

/-- The original caller retains its full refined Root profile after pruning
only the fourth55=14 alternative. -/
theorem caps_phase57_five_eleven_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (heleven : (rows.getD (base+57) []).getD 3 0=11) :
    ∃ m y z : Fin 19, ∃ a b : Fin 2,
      Terminal57FiveElevenOneClosed.ActualProfile rows base m y z a b ∧ m.val=9 := by
  obtain ⟨m,y,z,a,b,p⟩ :=
    Terminal57FiveElevenOneClosed.caps_phase57_five_eleven_refined_profile
      width rows hc base hb hfive heleven
  have m9 : m.val=9 := by
    rcases p.remaining with nine | fourteen
    · exact nine.1
    · exact False.elim (caps_phase57_five_eleven_fourteen_excluded
        width rows hc base hb hfive heleven (p.prior.mval.symm.trans fourteen.1))
  exact ⟨m,y,z,a,b,p,m9⟩

#print axioms caps_phase57_five_eleven_fourteen_excluded
#print axioms caps_phase57_five_eleven_nine_profile
end W20ScalarT240.Terminal57FiveElevenFourteenClosed
