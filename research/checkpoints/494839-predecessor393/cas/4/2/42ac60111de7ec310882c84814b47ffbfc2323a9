import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal58SeventeenNineZero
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
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤68) :
    base+s<240 ∧ (base+s+1)%240=base+(s+1) ∧ (base+s)%4=s%4 := by
  omega

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem seventeen_carry (l : Nat) (hl : l≤1) : (17+l)/10=1 := by
  omega

/-- The genuine shifted58/cut5 dual obstruction. The two zero cuts
belong to the same actual58 and59 rows at the unchanged index5. -/
theorem caps_phase58_seventeen_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw5 : 5≤width)
    (hentry : (rows.getD (base+58) []).take 5=[16,18,14,17,9])
    (h58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=0)
    (h59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0) :
    False := by
  have facts57 := phase_facts base 57 hb (by decide)
  have facts58 := phase_facts base 58 hb (by decide)
  have edge57 := actual_edge width rows hc (base+57) facts57.1
  have edge58 := actual_edge width rows hc (base+58) facts58.1
  rw [facts57.2.1] at edge57
  rw [facts58.2.1] at edge58
  have previousPhase : base+58-1=base+57 := by omega
  have edgeA : edgeB width (base+58-1) (rows.getD (base+57) [])
      (rows.getD (base+58) [])=true := by
    simpa only [previousPhase] using edge57
  have ports58 := edge_ports width (base+58) _ _ edge58
  have i3 : 3<(rows.getD (base+58) []).length := by
    rw [ports58.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<5) hw5
  have i4 : 4<(rows.getD (base+58) []).length := by
    rw [ports58.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5
  have h17 : (rows.getD (base+58) []).getD 3 0=17 :=
    take_value _ _ 5 3 (by decide) hentry
  have h9 : (rows.getD (base+58) []).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) hentry
  have link4 := lowCarryAt_succ (rows.getD (base+58) [])
    (leftLow (base+58) (cut (base+58))) 3 i3
  rw [h17] at link4
  have low4 : lowCarryAt (rows.getD (base+58) [])
      (leftLow (base+58) (cut (base+58))) 4=1 :=
    link4.trans (seventeen_carry _ (ports58.2.2.2.1 3))
  have low5 := lowCarryAt_succ (rows.getD (base+58) [])
    (leftLow (base+58) (cut (base+58))) 4 i4
  rw [h9,low4] at low5
  have previous : highDigitAt (rows.getD (base+58) [])
      (scalarCarry (base+58)) 4=9 := by
    simpa only [h9,h58] using
      highDigitAt_eq (rows.getD (base+58) []) (scalarCarry (base+58)) 4 i4
  have target : highCarryAt (rows.getD (base+59) [])
      (scalarCarry ((base+58+1)%240)) 5=0 := by
    simpa only [facts58.2.1] using h59
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+58)
    (rows.getD (base+57) []) (rows.getD (base+58) []) (rows.getD (base+59) [])
    edgeA edge58
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    5 (by decide) hw5 low5 h58 target previous

#print axioms caps_phase58_seventeen_nine_zero_excluded

end W20ScalarT240.Terminal58SeventeenNineZero
