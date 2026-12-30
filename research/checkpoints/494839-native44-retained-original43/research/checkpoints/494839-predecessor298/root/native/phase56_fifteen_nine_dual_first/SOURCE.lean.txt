import P196.W20ScalarT240.MovingColumnDualTrap

namespace W20ScalarT240.Terminal56FifteenNineDual
open ColumnNormalization MovingColumnDualTrap
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem prefix_length (q : List Nat)
    (h : q.take 4=[14,12,15,9]) : 4≤q.length := by
  have size := congrArg List.length h
  simp only [List.length_take,List.length_cons,List.length_nil] at size
  omega

private theorem prefix_low_one (l : Nat) (hl : l≤1) :
    (norm [14,12,15,9] l).2=1 := by
  have bits : l=0 ∨ l=1 := by omega
  rcases bits with rfl | rfl <;> rfl

theorem caps_phase56_fifteen_nine_dual_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+56) []).take 4=[14,12,15,9])
    (h56 : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4=0)
    (h57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=0) :
    False := by
  have ht56 : base+56<240 := by omega
  have ports := edge_ports width (base+56) _ _
    (actual_edge width rows hc (base+56) ht56)
  have length4 := prefix_length _ hentry
  have hw : 4≤width := by simpa only [ports.1] using length4
  have lo : lowCarryAt (rows.getD (base+56) [])
      (leftLow (base+56) (cut (base+56))) 4=1 := by
    change (norm ((rows.getD (base+56) []).take 4)
      (leftLow (base+56) (cut (base+56)))).2=1
    rw [hentry]
    exact prefix_low_one _ (leftLow_le_one _ _)
  have cell : (rows.getD (base+56) []).getD 3 0=9 := by
    have value : ((rows.getD (base+56) []).take 4).getD 3 0=9 :=
      congrArg (fun q : List Nat => q.getD 3 0) hentry
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,
      show 3<4 by decide,↓reduceIte] using value
  have digit : highDigitAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3=
      ((rows.getD (base+56) []).getD 3 0+
        highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4)%10 :=
    highDigitAt_eq _ _ 3 (Nat.lt_of_lt_of_le (by decide : 3<4) length4)
  have prev : highDigitAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3=9 := by
    simpa only [cell,h56] using digit
  rcases hb with rfl | rfl | rfl
  · exact moving_no_dual_trap width 56
      (rows.getD 55 []) (rows.getD 56 []) (rows.getD 57 [])
      (actual_edge width rows hc 55 (by decide))
      (actual_edge width rows hc 56 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      4 (by decide) hw lo h56 h57 prev
  · exact moving_no_dual_trap width 136
      (rows.getD 135 []) (rows.getD 136 []) (rows.getD 137 [])
      (actual_edge width rows hc 135 (by decide))
      (actual_edge width rows hc 136 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      4 (by decide) hw lo h56 h57 prev
  · exact moving_no_dual_trap width 216
      (rows.getD 215 []) (rows.getD 216 []) (rows.getD 217 [])
      (actual_edge width rows hc 215 (by decide))
      (actual_edge width rows hc 216 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      4 (by decide) hw lo h56 h57 prev

theorem caps_phase56_fifteen_nine_cut_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+56) []).take 4=[14,12,15,9])
    (h56 : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4=0) :
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=1 := by
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc (base+57) (by omega))
  have bound := ports57.2.2.2.2.1 3
  have nonzero : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3≠0 := by
    intro h57
    exact caps_phase56_fifteen_nine_dual_excluded width rows hc base hb hentry h56 h57
  omega

#print axioms caps_phase56_fifteen_nine_dual_excluded
#print axioms caps_phase56_fifteen_nine_cut_one
end W20ScalarT240.Terminal56FifteenNineDual
