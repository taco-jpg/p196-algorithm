import P196.W20ScalarT240.Terminal15TripleFutureActual
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal15LowClosed
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem predecessor_certificate : ∀ v w : Fin 19, ∀ d : Fin 2,
    (step 14 [17,v.val,w.val] d.val).take 3=[8,11,2] →
    v.val=12 ∧ w.val=9 ∧ d.val=0 := by
  decide +kernel

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_three (q : List Nat) (hq : 3≤q.length) :
    q.take 3=[headDigit q,q.getD 1 0,q.getD 2 0] := by
  cases q with
  | nil => simp at hq
  | cons x xs =>
    cases xs with
    | nil => simp at hq
    | cons y ys =>
      cases ys with
      | nil => simp at hq
      | cons z zs => rfl

private theorem low_fourteen (c : Nat) (hc : c≤1) :
    (norm [17,12,9] c).2=1 := by
  have h : c=0 ∨ c=1 := by omega
  rcases h with rfl | rfl <;> rfl

theorem caps_phase15_8112_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+15) []).take 3=[8,11,2]) : False := by
  have hw := caps_width_three width rows hc
  have pair15 : (rows.getD (base+15) []).take 2=[8,11] := by
    have h := congrArg (fun q : List Nat => q.take 2) hentry
    simpa only [List.take_take] using h
  have r15 : (rows.getD (base+15) []).getD 2 0=2 := by
    have h := congrArg (fun q : List Nat => q.getD 2 0) hentry
    dsimp only at h
    rw [take_getD _ 3 2 (by decide)] at h
    exact h
  have hi15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 3=0 := by
    have p := (Terminal15TripleFuture.caps_phase15_eleven_future width rows hc base hb pair15).2
    rcases p with low | high
    · exact low.2
    · omega
  have ports14 := edge_ports width (base+14) _ _
    (actual_edge width rows hc (base+14) (by omega))
  have head14 : headDigit (rows.getD (base+14) [])=17 := by
    have h := caps_head_bulk_except45 width rows hc (base+14) (by omega)
      (by rcases hb with rfl | rfl | rfl <;> decide)
    rcases hb with rfl | rfl | rfl <;> exact h
  let v := (rows.getD (base+14) []).getD 1 0
  let w := (rows.getD (base+14) []).getD 2 0
  have q14 : (rows.getD (base+14) []).take 3=[17,v,w] := by
    simpa only [head14] using take_three (rows.getD (base+14) [])
      (by rw [ports14.1]; exact hw)
  have vb : v≤18 := ports14.2.2.1 v (List.mem_of_mem_take (by rw [q14]; simp))
  have wb : w≤18 := ports14.2.2.1 w (List.mem_of_mem_take (by rw [q14]; simp))
  obtain ⟨d,da,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 3 (by decide) hw 3 (by decide)
  have selected : (step 14 [17,v,w] d.val).take 3=[8,11,2] := by
    change (rows.getD (base+15) []).take 3=
      (step 14 ((rows.getD (base+14) []).take 3) d.val).take 3 at e14
    rw [q14] at e14
    exact e14.symm.trans hentry
  obtain ⟨v12,w9,d0⟩ := predecessor_certificate ⟨v,by omega⟩ ⟨w,by omega⟩ d selected
  change v=12 at v12
  change w=9 at w9
  have fixed14 : (rows.getD (base+14) []).take 3=[17,12,9] := by
    simpa only [v12,w9] using q14
  have hi14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 3=0 :=
    da.symm.trans d0
  have lo14 : lowCarryAt (rows.getD (base+14) [])
      (leftLow (base+14) (cut (base+14))) 3=1 := by
    change (norm ((rows.getD (base+14) []).take 3)
      (leftLow (base+14) (cut (base+14)))).2=1
    rw [fixed14]
    exact low_fourteen _ (leftLow_le_one _ _)
  have prev : highDigitAt (rows.getD (base+14) []) (scalarCarry (base+14)) 2=9 := by
    have h := highDigitAt_eq (rows.getD (base+14) []) (scalarCarry (base+14)) 2
      (by rw [ports14.1]; omega)
    change (rows.getD (base+14) []).getD 2 0=9 at w9
    rw [w9,hi14] at h
    exact h
  rcases hb with rfl | rfl | rfl
  · exact ShiftedColumnDualTrap.shifted_no_dual_trap width 14
      (rows.getD 13 []) (rows.getD 14 []) (rows.getD 15 [])
      (actual_edge width rows hc 13 (by decide))
      (actual_edge width rows hc 14 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      3 (by decide) hw lo14 hi14 hi15 prev
  · exact ShiftedColumnDualTrap.shifted_no_dual_trap width 94
      (rows.getD 93 []) (rows.getD 94 []) (rows.getD 95 [])
      (actual_edge width rows hc 93 (by decide))
      (actual_edge width rows hc 94 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      3 (by decide) hw lo14 hi14 hi15 prev
  · exact ShiftedColumnDualTrap.shifted_no_dual_trap width 174
      (rows.getD 173 []) (rows.getD 174 []) (rows.getD 175 [])
      (actual_edge width rows hc 173 (by decide))
      (actual_edge width rows hc 174 (by decide))
      (by decide) (by decide) (by decide) (by decide)
      3 (by decide) hw lo14 hi14 hi15 prev

theorem caps_phase15_third_ne_two
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+15) []).getD 2 0≠2 := by
  intro bad
  obtain ⟨k,r,a,b,_ka,rr,_aa,_ba,q15,profile⟩ :=
    Terminal15TripleFuture.caps_phase15_triple_profile width rows hc base hb
  have r2 : r.val=2 := rr.trans bad
  rcases profile with h | h | h | h | h | h
  · have k0 : k.val=0 := h.1
    exact caps_phase15_8112_excluded width rows hc base hb
      (by simpa only [k0,r2] using q15)
  all_goals omega

theorem caps_phase15_eleven_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hp : (rows.getD (base+15) []).take 2=[8,11]) :
    (rows.getD (base+15) []).getD 2 0=6 ∧
    highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 3=1 ∧
    (rows.getD (base+17) []).take 2=[10,7] := by
  have p := Terminal15TripleFuture.caps_phase15_eleven_future width rows hc base hb hp
  have no_two := caps_phase15_third_ne_two width rows hc base hb
  rcases p.2 with two | six
  · exact False.elim (no_two two.1)
  · exact ⟨six.1,six.2,p.1⟩

theorem caps_phase15_third_refined
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+15) []).getD 2 0=6 ∨
    (rows.getD (base+15) []).getD 2 0=9 ∨
    (rows.getD (base+15) []).getD 2 0=12 ∨
    (rows.getD (base+15) []).getD 2 0=14 ∨
    (rows.getD (base+15) []).getD 2 0=16 := by
  have cover := Terminal15TripleFuture.caps_phase15_third_cover width rows hc base hb
  have no_two := caps_phase15_third_ne_two width rows hc base hb
  omega

#print axioms predecessor_certificate
#print axioms caps_phase15_8112_excluded
#print axioms caps_phase15_third_ne_two
#print axioms caps_phase15_eleven_six
#print axioms caps_phase15_third_refined
end W20ScalarT240.Terminal15LowClosed
