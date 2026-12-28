import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal18FourteenNineDual
open ColumnNormalization ShiftedColumnDualTrap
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
    (h : q.take 7=[1,15,12,17,13,14,9]) : 7≤q.length := by
  have size := congrArg List.length h
  simp only [List.length_take,List.length_cons,List.length_nil] at size
  omega

private theorem prefix_low_one (l : Nat) (hl : l≤1) :
    (norm [1,15,12,17,13,14,9] l).2=1 := by
  have bits : l=0 ∨ l=1 := by omega
  rcases bits with rfl | rfl <;> rfl

theorem caps_phase18_fourteen_nine_dual_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+18) []).take 7=[1,15,12,17,13,14,9])
    (h18 : highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 7=0)
    (h19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7=0) :
    False := by
  have ht18 : base+18<240 := by omega
  have ports := edge_ports width (base+18) _ _
    (actual_edge width rows hc (base+18) ht18)
  have length7 := prefix_length _ hentry
  have hw : 7≤width := by simpa only [ports.1] using length7
  have lo : lowCarryAt (rows.getD (base+18) [])
      (leftLow (base+18) (cut (base+18))) 7=1 := by
    change (norm ((rows.getD (base+18) []).take 7)
      (leftLow (base+18) (cut (base+18)))).2=1
    rw [hentry]
    exact prefix_low_one _ (leftLow_le_one _ _)
  have cell : (rows.getD (base+18) []).getD 6 0=9 := by
    have value : ((rows.getD (base+18) []).take 7).getD 6 0=9 :=
      congrArg (fun q : List Nat => q.getD 6 0) hentry
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,
      show 6<7 by decide,↓reduceIte] using value
  have digit : highDigitAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6=
      ((rows.getD (base+18) []).getD 6 0+
        highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 7)%10 :=
    highDigitAt_eq _ _ 6 (Nat.lt_of_lt_of_le (by decide : 6<7) length7)
  have prev : highDigitAt (rows.getD (base+18) []) (scalarCarry (base+18)) 6=9 := by
    simpa only [cell,h18] using digit
  rcases hb with rfl | rfl | rfl
  · exact shifted_no_dual_trap width 18
      (rows.getD 17 []) (rows.getD 18 []) (rows.getD 19 [])
      (actual_edge width rows hc 17 (by decide))
      (actual_edge width rows hc 18 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      7 (by decide) hw lo h18 h19 prev
  · exact shifted_no_dual_trap width 98
      (rows.getD 97 []) (rows.getD 98 []) (rows.getD 99 [])
      (actual_edge width rows hc 97 (by decide))
      (actual_edge width rows hc 98 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      7 (by decide) hw lo h18 h19 prev
  · exact shifted_no_dual_trap width 178
      (rows.getD 177 []) (rows.getD 178 []) (rows.getD 179 [])
      (actual_edge width rows hc 177 (by decide))
      (actual_edge width rows hc 178 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      7 (by decide) hw lo h18 h19 prev

#print axioms caps_phase18_fourteen_nine_dual_excluded
end W20ScalarT240.Terminal18FourteenNineDual
