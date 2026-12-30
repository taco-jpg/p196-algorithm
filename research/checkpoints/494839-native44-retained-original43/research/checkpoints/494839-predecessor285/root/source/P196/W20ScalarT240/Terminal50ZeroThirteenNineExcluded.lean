import P196.W20ScalarT240.Terminal25WidthBoundary
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal50ZeroThirteenNine
open ExceptionalPrefix ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

private theorem phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+50)-1=base+49 ∧ (base+49+1)%240=base+50 ∧
    (base+50+1)%240=base+51 ∧ base+49<240 ∧ base+50<240 ∧
    clock ((base+50)-1)=0 ∧ advance ((base+50)-1)≠1 ∧
    clock (base+50)=1 ∧ advance (base+50)≠1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem low_one (l : Nat) (hl : l≤1) : (norm [0,13,9] l).2=1 := by
  have choices : l=0 ∨ l=1 := by omega
  rcases choices with rfl | rfl <;> rfl

theorem caps_phase50_zero_thirteen_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (q50 : (rows.getD (base+50) []).take 3=[0,13,9])
    (cut50 : highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 3=0)
    (cut51 : highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 3=0) : False := by
  have hw : 3≤width := Nat.le_trans (by decide)
    (Terminal25WidthBoundary.caps_width_four width rows hc)
  obtain ⟨prev,nextA,nextB,ltA,ltB,clockA,advanceA,clockB,advanceB⟩ := phases base hb
  have edgeA0 := actual_edge width rows hc (base+49) ltA
  have edgeB0 := actual_edge width rows hc (base+50) ltB
  have ports50 := edge_ports width (base+50) _ _ edgeB0
  have edgeA : edgeB width ((base+50)-1) (rows.getD (base+49) [])
      (rows.getD (base+50) [])=true := by
    simpa only [prev,nextA] using edgeA0
  have edgeB' : edgeB width (base+50) (rows.getD (base+50) [])
      (rows.getD (base+51) [])=true := by
    simpa only [nextB] using edgeB0
  have loB : lowCarryAt (rows.getD (base+50) [])
      (leftLow (base+50) (cut (base+50))) 3=1 := by
    change (norm ((rows.getD (base+50) []).take 3)
      (leftLow (base+50) (cut (base+50)))).2=1
    rw [q50]
    exact low_one _ (leftLow_le_one _ _)
  have value50 : (rows.getD (base+50) []).getD 2 0=9 :=
    take_value _ _ 3 2 (by decide) q50
  have digitB : highDigitAt (rows.getD (base+50) []) (scalarCarry (base+50)) 2=9 := by
    rw [highDigitAt_eq _ _ 2
      (by rw [ports50.1]; exact Nat.lt_of_lt_of_le (by decide) hw)]
    change ((rows.getD (base+50) []).getD 2 0+
      highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 3)%10=9
    rw [value50,cut50]
  have hiC : highCarryAt (rows.getD (base+51) [])
      (scalarCarry ((base+50+1)%240)) 3=0 := by
    simpa only [nextB] using cut51
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+50)
    (rows.getD (base+49) []) (rows.getD (base+50) []) (rows.getD (base+51) [])
    edgeA edgeB' clockA advanceA clockB advanceB 3 (by decide) hw
    loB cut50 hiC digitB

#print axioms caps_phase50_zero_thirteen_nine_zero_excluded
end W20ScalarT240.Terminal50ZeroThirteenNine
