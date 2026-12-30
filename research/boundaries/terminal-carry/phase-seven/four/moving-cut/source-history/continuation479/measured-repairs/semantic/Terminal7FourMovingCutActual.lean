import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.Terminal76BoundaryAlgebra
import P196.W20ScalarT240.MovingColumnDualTrap
import P196.W20ScalarT240.MovingColumnDeadEnds
import P196.W20ScalarT240.OuterHead

namespace W20ScalarT240.Terminal7FourMovingCut
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat :=
  rows.getD (base+s) []

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

theorem phase7_four_low_exit (c : Nat) (hc : c≤1) :
    (norm [10,6,4,5,9,9,4] c).2=0 := by
  have cases : c=0 ∨ c=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem phase8_nine_low_exit (c : Nat) (hc : c≤1) :
    (norm [1,13,8,10,18,18,9] c).2=1 := by
  have cases : c=0 ∨ c=1 := by omega
  rcases cases with rfl | rfl <;> rfl

theorem caps_phase8_nine_cut_sum
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (source : (Q rows base 7).take 7=[10,6,4,5,9,9,4])
    (image : (Q rows base 8).take 7=[1,13,8,10,18,18,9])
    (high7 : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=1) :
    highCarryAt (Q rows base 8) (scalarCarry (base+8)) 7+
      highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6=1 := by
  have low7 : lowCarryAt (Q rows base 7) (leftLow (base+7) (cut (base+7))) 7=0 := by
    change (norm ((Q rows base 7).take 7) (leftLow (base+7) (cut (base+7)))).2=0
    rw [source]
    exact phase7_four_low_exit _ (leftLow_le_one _ _)
  have low8 : lowCarryAt (Q rows base 8) (leftLow (base+8) (cut (base+8))) 7=1 := by
    change (norm ((Q rows base 8).take 7) (leftLow (base+8) (cut (base+8)))).2=1
    rw [image]
    exact phase8_nine_low_exit _ (leftLow_le_one _ _)
  have ports8 := edge_ports width (base+8) _ _
    (actual_edge width rows hc (base+8) (by omega))
  have ports9 := edge_ports width (base+9) _ _
    (actual_edge width rows hc (base+9) (by omega))
  have bound8 : highCarryAt (Q rows base 8) (scalarCarry (base+8)) 7≤1 :=
    ports8.2.2.2.2.1 7
  have bound9 : highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6≤1 :=
    ports9.2.2.2.2.1 6
  have value8 : (Q rows base 8).getD 6 0=9 := take_value _ _ 7 6 (by decide) image
  have digit := highDigitAt_eq (Q rows base 8) (scalarCarry (base+8)) 6
    (by rw [ports8.1]; omega)
  change highDigitAt (Q rows base 8) (scalarCarry (base+8)) 6=
    ((Q rows base 8).getD 6 0+highCarryAt (Q rows base 8) (scalarCarry (base+8)) 7)%10 at digit
  rw [value8] at digit
  have prev : base+8-1=base+7 := by omega
  have next7 : (base+7+1)%240=base+8 := by omega
  have next8 : (base+8+1)%240=base+9 := by omega
  have edge7 : edgeB width (base+8-1) (Q rows base 7) (Q rows base 8)=true := by
    simpa only [Q,prev,next7] using actual_edge width rows hc (base+7) (by omega)
  have edge8 : edgeB width (base+8) (Q rows base 8) (Q rows base 9)=true := by
    simpa only [Q,next8] using actual_edge width rows hc (base+8) (by omega)
  by_cases goal : highCarryAt (Q rows base 8) (scalarCarry (base+8)) 7+
      highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6=1
  · exact goal
  · have alternatives :
        (highCarryAt (Q rows base 8) (scalarCarry (base+8)) 7=0 ∧
          highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6=0) ∨
        (highCarryAt (Q rows base 8) (scalarCarry (base+8)) 7=1 ∧
          highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6=1) := by omega
    rcases alternatives with ⟨h8,h9⟩ | ⟨h8,h9⟩
    · have previous : highDigitAt (Q rows base 8) (scalarCarry (base+8)) (7-1)=9 := by
        simpa only [h8] using digit
      exact False.elim (MovingColumnDualTrap.moving_no_dual_trap width (base+8)
        (Q rows base 7) (Q rows base 8) (Q rows base 9) edge7 edge8
        (by rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        7 (by decide) hw low8 h8
        (by simpa only [next8] using h9) previous)
    · have previous : highDigitAt (Q rows base 8) (scalarCarry (base+8)) (7-1)=0 := by
        simpa only [h8] using digit
      exact False.elim (MovingColumnDeadEnds.moving_no_high_dead_end width (base+8)
        (Q rows base 7) (Q rows base 8) (Q rows base 9) edge7 edge8
        (by rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        7 (by decide) hw low7 high7 low8 h8
        (by simpa only [next8] using h9) previous)


theorem caps_phase7_four_next_cut_sum
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (source : (Q rows base 7).take 7=[10,6,4,5,9,9,4])
    (high7 : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7=1) :
    7≤width ∧
    (Q rows base 8).take 7=[1,13,8,10,18,18,9] ∧
    highCarryAt (Q rows base 8) (scalarCarry (base+8)) 7+
      highCarryAt (Q rows base 9) (scalarCarry (base+9)) 6=1 := by
  have ports7 := edge_ports width (base+7) _ _
    (actual_edge width rows hc (base+7) (by omega))
  have length7 : (Q rows base 7).length=width := ports7.1
  have length_take := congrArg List.length source
  have hw : 7≤width := by
    simp only [List.length_take,List.length_cons,List.length_nil,length7] at length_take
    omega
  obtain ⟨c,cc,image⟩ := caps_forward_prefix width rows hc base hb
    7 (by decide) 7 (by decide) hw 7 (by decide)
  have cut7 : c.val=highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7 := cc
  have cone : c.val=1 := cut7.trans high7
  have next : (Q rows base 8).take 7=[1,13,8,10,18,18,9] := by
    change (Q rows base 8).take 7=
      (step 7 ((Q rows base 7).take 7) c.val).take 7 at image
    rw [source,cone] at image
    exact image
  exact ⟨hw,next,caps_phase8_nine_cut_sum width rows hc base hb hw source next high7⟩

#print axioms phase7_four_low_exit
#print axioms phase8_nine_low_exit
#print axioms caps_phase8_nine_cut_sum
#print axioms caps_phase7_four_next_cut_sum

end W20ScalarT240.Terminal7FourMovingCut
