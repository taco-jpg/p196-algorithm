import P196.W20ScalarT240.Terminal11ZeroFiveFourthActual
import P196.W20ScalarT240.MovingColumnDeadEnds

namespace W20ScalarT240.Terminal11ZeroFiveClosed
open ExceptionalPrefix Terminal76Boundary ColumnNormalization Terminal11ZeroFiveFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem four_case (a b c : Nat) (q12 q13 : List Nat)
    (h : FourthProfile 1 4 a b c q12 q13) :
    a=1 ∧ b=1 ∧ c=1 ∧ q12=[3,14,10,9] := by
  rcases h with h | h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · rcases h with ⟨_,_,ha,hb,hc,hq,_⟩
    exact ⟨ha,hb,hc,hq⟩
  · omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem low11 (c : Nat) (hc : c≤1) : (norm [1,7,5,4] c).2=0 := by
  have h : c=0 ∨ c=1 := by omega
  rcases h with rfl | rfl <;> rfl

private theorem low12 (c : Nat) (hc : c≤1) : (norm [3,14,10,9] c).2=1 := by
  have h : c=0 ∨ c=1 := by omega
  rcases h with rfl | rfl <;> rfl

theorem caps_phase11_1754_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+11) []).take 4=[1,7,5,4]) : False := by
  have ports11 := edge_ports width (base+11) _ _
    (actual_edge width rows hc (base+11) (by omega))
  have ports12 := edge_ports width (base+12) _ _
    (actual_edge width rows hc (base+12) (by omega))
  have hw : 4≤width := by
    have h := congrArg List.length hentry
    simp only [List.length_take,List.length_cons,List.length_nil] at h
    rw [ports11.1] at h
    omega
  have triple : (rows.getD (base+11) []).take 3=[1,7,5* (1 : Fin 2).val] := by
    have h := congrArg (fun q : List Nat => q.take 3) hentry
    simpa only [List.take_take] using h
  obtain ⟨x,a,b,c,_xx,aa,ba,ca,q11,profile⟩ :=
    caps_phase11_zero_five_fourth_profile width rows hc base hb hw 1 triple
  have x4 : x.val=4 := by
    have h := congrArg (fun q : List Nat => q.getD 3 0) (q11.symm.trans hentry)
    exact h
  have fixed : FourthProfile 1 4 a.val b.val c.val
      ((rows.getD (base+12) []).take 4) ((rows.getD (base+13) []).take 3) := by
    simpa only [x4] using profile
  obtain ⟨a1,b1,c1,q12⟩ := four_case a.val b.val c.val _ _ fixed
  have ha : highCarryAt (rows.getD (base+11) []) (scalarCarry (base+11)) 4=1 := aa.symm.trans a1
  have hb12 : highCarryAt (rows.getD (base+12) []) (scalarCarry (base+12)) 4=1 := ba.symm.trans b1
  have hc13 : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 3=1 := ca.symm.trans c1
  have la : lowCarryAt (rows.getD (base+11) [])
      (leftLow (base+11) (cut (base+11))) 4=0 := by
    change (norm ((rows.getD (base+11) []).take 4)
      (leftLow (base+11) (cut (base+11)))).2=0
    rw [hentry]
    exact low11 _ (leftLow_le_one _ _)
  have lb : lowCarryAt (rows.getD (base+12) [])
      (leftLow (base+12) (cut (base+12))) 4=1 := by
    change (norm ((rows.getD (base+12) []).take 4)
      (leftLow (base+12) (cut (base+12)))).2=1
    rw [q12]
    exact low12 _ (leftLow_le_one _ _)
  have b9 : (rows.getD (base+12) []).getD 3 0=9 := by
    have h := congrArg (fun q : List Nat => q.getD 3 0) q12
    dsimp only at h
    rw [take_getD _ 4 3 (by decide)] at h
    exact h
  have prev : highDigitAt (rows.getD (base+12) []) (scalarCarry (base+12)) 3=0 := by
    have h := highDigitAt_eq (rows.getD (base+12) []) (scalarCarry (base+12)) 3
      (by rw [ports12.1]; omega)
    rw [b9,hb12] at h
    exact h
  rcases hb with rfl | rfl | rfl
  · exact MovingColumnDeadEnds.moving_no_high_dead_end width 12
      (rows.getD 11 []) (rows.getD 12 []) (rows.getD 13 [])
      (actual_edge width rows hc 11 (by decide))
      (actual_edge width rows hc 12 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      4 (by decide) hw la ha lb hb12 hc13 prev
  · exact MovingColumnDeadEnds.moving_no_high_dead_end width 92
      (rows.getD 91 []) (rows.getD 92 []) (rows.getD 93 [])
      (actual_edge width rows hc 91 (by decide))
      (actual_edge width rows hc 92 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      4 (by decide) hw la ha lb hb12 hc13 prev
  · exact MovingColumnDeadEnds.moving_no_high_dead_end width 172
      (rows.getD 171 []) (rows.getD 172 []) (rows.getD 173 [])
      (actual_edge width rows hc 171 (by decide))
      (actual_edge width rows hc 172 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      4 (by decide) hw la ha lb hb12 hc13 prev

theorem caps_phase11_zero_five_fourth_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) :
    (k.val=0 ∧
      ((rows.getD (base+11) []).getD 3 0=10 ∨
       (rows.getD (base+11) []).getD 3 0=12 ∨
       (rows.getD (base+11) []).getD 3 0=17)) ∨
    (k.val=1 ∧
      ((rows.getD (base+11) []).getD 3 0=0 ∨
       (rows.getD (base+11) []).getD 3 0=2 ∨
       (rows.getD (base+11) []).getD 3 0=7)) := by
  obtain ⟨x,a,b,c,xx,_aa,_ba,_ca,q11,h⟩ :=
    caps_phase11_zero_five_fourth_profile width rows hc base hb hw k hentry
  have cover := profile_cover k.val x.val a.val b.val c.val _ _ h
  rcases cover with low | ⟨k1,high⟩
  · exact Or.inl (by simpa only [xx] using low)
  · rcases high with x0 | x2 | x4 | x7
    · exact Or.inr ⟨k1,Or.inl (xx.symm.trans x0)⟩
    · exact Or.inr ⟨k1,Or.inr (Or.inl (xx.symm.trans x2))⟩
    · exact False.elim (caps_phase11_1754_excluded width rows hc base hb
        (by simpa only [k1,x4] using q11))
    · exact Or.inr ⟨k1,Or.inr (Or.inr (xx.symm.trans x7))⟩

#print axioms four_case
#print axioms caps_phase11_1754_excluded
#print axioms caps_phase11_zero_five_fourth_refined
end W20ScalarT240.Terminal11ZeroFiveClosed
