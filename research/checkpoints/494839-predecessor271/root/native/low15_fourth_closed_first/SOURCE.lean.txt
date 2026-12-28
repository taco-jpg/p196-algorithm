import P196.W20ScalarT240.Terminal15LowFourthActual
import P196.W20ScalarT240.MovingColumnDualTrap

namespace W20ScalarT240.Terminal15LowFourthClosed
open ExceptionalPrefix Terminal76Boundary ColumnNormalization Terminal15LowFourth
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

private theorem low16 (c : Nat) (hc : c≤1) : (norm [17,2,14,9] c).2=1 := by
  have h : c=0 ∨ c=1 := by omega
  rcases h with rfl | rfl <;> rfl

theorem caps_phase15_low_bad_fourth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hp : (rows.getD (base+15) []).take 2=[8,11])
    (bad : (rows.getD (base+15) []).getD 3 0=9 ∨
      (rows.getD (base+15) []).getD 3 0=14) : False := by
  obtain ⟨w,e,f,g,ww,_ea,fa,ga,_q15,p⟩ :=
    caps_phase15_low_fourth_profile width rows hc base hb hw hp
  have wb : w.val=9 ∨ w.val=14 := by omega
  obtain ⟨q16,f0,g0⟩ := profile_bad_fourth w.val e.val f.val g.val _ _ p wb
  have hb16 : highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 4=0 := fa.symm.trans f0
  have hc17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=0 := ga.symm.trans g0
  have ports16 := edge_ports width (base+16) _ _
    (actual_edge width rows hc (base+16) (by omega))
  have lb : lowCarryAt (rows.getD (base+16) [])
      (leftLow (base+16) (cut (base+16))) 4=1 := by
    change (norm ((rows.getD (base+16) []).take 4)
      (leftLow (base+16) (cut (base+16)))).2=1
    rw [q16]
    exact low16 _ (leftLow_le_one _ _)
  have b9 : (rows.getD (base+16) []).getD 3 0=9 := by
    have h := congrArg (fun q : List Nat => q.getD 3 0) q16
    dsimp only at h
    rw [take_getD _ 4 3 (by decide)] at h
    exact h
  have prev : highDigitAt (rows.getD (base+16) []) (scalarCarry (base+16)) 3=9 := by
    have h := highDigitAt_eq (rows.getD (base+16) []) (scalarCarry (base+16)) 3
      (by rw [ports16.1]; omega)
    rw [b9,hb16] at h
    exact h
  rcases hb with rfl | rfl | rfl
  · exact MovingColumnDualTrap.moving_no_dual_trap width 16
      (rows.getD 15 []) (rows.getD 16 []) (rows.getD 17 [])
      (actual_edge width rows hc 15 (by decide))
      (actual_edge width rows hc 16 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      4 (by decide) hw lb hb16 hc17 prev
  · exact MovingColumnDualTrap.moving_no_dual_trap width 96
      (rows.getD 95 []) (rows.getD 96 []) (rows.getD 97 [])
      (actual_edge width rows hc 95 (by decide))
      (actual_edge width rows hc 96 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      4 (by decide) hw lb hb16 hc17 prev
  · exact MovingColumnDualTrap.moving_no_dual_trap width 176
      (rows.getD 175 []) (rows.getD 176 []) (rows.getD 177 [])
      (actual_edge width rows hc 175 (by decide))
      (actual_edge width rows hc 176 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      4 (by decide) hw lb hb16 hc17 prev

theorem caps_phase15_low_fourth_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hp : (rows.getD (base+15) []).take 2=[8,11]) :
    (rows.getD (base+15) []).getD 3 0=10 ∨
    (rows.getD (base+15) []).getD 3 0=11 ∨
    (rows.getD (base+15) []).getD 3 0=15 ∨
    (rows.getD (base+15) []).getD 3 0=16 := by
  have cover := caps_phase15_low_fourth_cover width rows hc base hb hw hp
  have excluded : ¬((rows.getD (base+15) []).getD 3 0=9 ∨
      (rows.getD (base+15) []).getD 3 0=14) :=
    caps_phase15_low_bad_fourth_excluded width rows hc base hb hw hp
  omega

theorem caps_phase17_low15_six_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hp : (rows.getD (base+15) []).take 2=[8,11]) :
    ((rows.getD (base+17) []).take 3=[10,7,6] ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=0) ∨
    ((rows.getD (base+17) []).take 3=[10,7,8] ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=1) := by
  obtain ⟨w,e,f,g,ww,_ea,_fa,ga,_q15,p⟩ :=
    caps_phase15_low_fourth_profile width rows hc base hb hw hp
  rcases p with p | p | p | p | p | p
  · exact False.elim (caps_phase15_low_bad_fourth_excluded width rows hc base hb hw hp
      (Or.inl (ww.symm.trans p.1)))
  · exact False.elim (caps_phase15_low_bad_fourth_excluded width rows hc base hb hw hp
      (Or.inr (ww.symm.trans p.1)))
  · rcases p with ⟨_,_,g0,_,q17⟩
    exact Or.inl ⟨q17,ga.symm.trans g0⟩
  · rcases p with ⟨_,_,g0,_,q17⟩
    exact Or.inl ⟨q17,ga.symm.trans g0⟩
  · rcases p with ⟨_,_,g1,_,q17⟩
    exact Or.inr ⟨q17,ga.symm.trans g1⟩
  · rcases p with ⟨_,_,g1,_,q17⟩
    exact Or.inr ⟨q17,ga.symm.trans g1⟩

#print axioms caps_phase15_low_bad_fourth_excluded
#print axioms caps_phase15_low_fourth_refined
#print axioms caps_phase17_low15_six_eight
end W20ScalarT240.Terminal15LowFourthClosed
