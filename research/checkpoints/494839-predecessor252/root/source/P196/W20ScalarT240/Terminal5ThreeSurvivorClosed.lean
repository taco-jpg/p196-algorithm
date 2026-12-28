import P196.W20ScalarT240.ShiftedColumnTrap
import P196.W20ScalarT240.Terminal5ThreeSurvivorActual

/-! The surviving actual early prefixes enter the shifted-column trap.
Both normalization exits belong to the identical phase10 word. -/
namespace W20ScalarT240.Terminal5ThreeSurvivorClosed
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem prefix_low_zero (l : Nat) (hl : l≤1) :
    (norm [11,0,9,9] l).2=0 := by
  have hc : l=0 ∨ l=1 := by omega
  rcases hc with rfl | rfl <;> rfl

theorem caps_phase10_11099_cuts_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+10) []).take 4=[11,0,9,9])
    (highD : highCarryAt (rows.getD (base+10) []) (scalarCarry (base+10)) 4=1)
    (highE : highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 4=1) :
    False := by
  have prev : base+10-1=base+9 := by omega
  have mod75 : (base+9+1)%240=base+10 := by omega
  have mod76 : (base+10+1)%240=base+11 := by omega
  have edge75 : edgeB width (base+9)
      (rows.getD (base+9) []) (rows.getD (base+10) [])=true := by
    simpa only [mod75] using actual_edge width rows hc (base+9) (by omega)
  have edge76 : edgeB width (base+10)
      (rows.getD (base+10) []) (rows.getD (base+11) [])=true := by
    simpa only [mod76] using actual_edge width rows hc (base+10) (by omega)
  have lenD := (edge_ports width (base+10) _ _ edge76).1
  have value : (rows.getD (base+10) []).getD 3 0=9 := by
    have h : ((rows.getD (base+10) []).take 4).getD 3 0=9 :=
      congrArg (fun q : List Nat => q.getD 3 0) hentry
    rw [take_getD _ 4 3 (by decide)] at h
    exact h
  have lowD : lowCarryAt (rows.getD (base+10) [])
      (leftLow (base+10) (cut (base+10))) 4=0 := by
    change (norm ((rows.getD (base+10) []).take 4)
      (leftLow (base+10) (cut (base+10)))).2=0
    rw [hentry]
    exact prefix_low_zero _ (leftLow_le_one _ _)
  have digitD : highDigitAt (rows.getD (base+10) []) (scalarCarry (base+10)) 3=0 := by
    have h := highDigitAt_eq (rows.getD (base+10) []) (scalarCarry (base+10)) 3
      (by rw [lenD]; exact Nat.lt_of_lt_of_le (by decide : 3<4) hw)
    rw [value,highD] at h
    exact h
  apply ShiftedColumnTrap.shifted_no_trap width (base+10)
    (rows.getD (base+9) []) (rows.getD (base+10) []) (rows.getD (base+11) [])
    (by simpa only [prev] using edge75) edge76
    (by rw [prev]; rcases hb with rfl | rfl | rfl <;> decide)
    (by rw [prev]; rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    (by rcases hb with rfl | rfl | rfl <;> decide)
    4 (by decide) hw lowD highD
  · simpa only [mod76] using highE
  · exact digitD

#print axioms caps_phase10_11099_cuts_excluded

theorem caps_phase5_7103_survivors_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (k n : Nat) (hn : Terminal5ThreeSurvivor.survivor k n)
    (hentry : (rows.getD (base+5) []).take 5=[7,10,3,k,n]) : False := by
  obtain ⟨_h5,_h7,_h9,h10,h11,q10,_q11⟩ :=
    Terminal5ThreeSurvivor.caps_phase5_7103_survivor_profile
      width rows hc base hb hw k n hn hentry
  exact caps_phase10_11099_cuts_excluded width rows hc base hb
    (Nat.le_trans (by decide : 4≤5) hw) q10 h10 h11

#print axioms caps_phase5_7103_survivors_excluded
end W20ScalarT240.Terminal5ThreeSurvivorClosed
