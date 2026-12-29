import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal54FourteenNineZero
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤64) :
    base+s<240 ∧ (base+s+1)%240=base+(s+1) ∧ (base+s)%4=s%4 := by
  omega

private theorem phase54_previous (base : Nat) : base+54-1=base+53 := by
  omega

private theorem fourteen_carry (l : Nat) (hl : l≤1) : (14+l)/10=1 := by
  omega

/-- The same shifted54/cut6 dual obstruction, with actual fifth14.
No source16 or source12 profile is assumed. -/
theorem caps_phase54_fourteen_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (h14 : (rows.getD (base+54) []).getD 4 0=14)
    (h9 : (rows.getD (base+54) []).getD 5 0=9)
    (h54 : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 6=0)
    (h55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=0) :
    False := by
  have facts53 := phase_facts base 53 hb (by decide)
  have facts54 := phase_facts base 54 hb (by decide)
  have edge53 := actual_edge width rows hc (base+53) facts53.1
  have edge54 := actual_edge width rows hc (base+54) facts54.1
  rw [facts53.2.1] at edge53
  rw [facts54.2.1] at edge54
  have previousPhase := phase54_previous base
  have edgeA : edgeB width (base+54-1) (rows.getD (base+53) [])
      (rows.getD (base+54) [])=true := by
    simpa only [previousPhase] using edge53
  have ports54 := edge_ports width (base+54) _ _ edge54
  have i4 : 4<(rows.getD (base+54) []).length := by
    rw [ports54.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<6) hw6
  have i5 : 5<(rows.getD (base+54) []).length := by
    rw [ports54.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
  have link5 := lowCarryAt_succ (rows.getD (base+54) [])
    (leftLow (base+54) (cut (base+54))) 4 i4
  rw [h14] at link5
  have low5 : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 5=1 :=
    link5.trans (fourteen_carry _ (ports54.2.2.2.1 4))
  have low6 := lowCarryAt_succ (rows.getD (base+54) [])
    (leftLow (base+54) (cut (base+54))) 5 i5
  rw [h9,low5] at low6
  have previous : highDigitAt (rows.getD (base+54) [])
      (scalarCarry (base+54)) 5=9 := by
    simpa only [h9,h54] using
      highDigitAt_eq (rows.getD (base+54) []) (scalarCarry (base+54)) 5 i5
  have target : highCarryAt (rows.getD (base+55) [])
      (scalarCarry ((base+54+1)%240)) 6=0 := by
    simpa only [facts54.2.1] using h55
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+54)
    (rows.getD (base+53) []) (rows.getD (base+54) []) (rows.getD (base+55) [])
    edgeA edge54
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    6 (by decide) hw6 low6 h54 target previous

#print axioms caps_phase54_fourteen_nine_zero_excluded

end W20ScalarT240.Terminal54FourteenNineZero
