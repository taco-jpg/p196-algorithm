import P196.Boundaries.V3Junctions.BackwardCompatibility.HandCoupled

/-! Exact consequence for the fixed U1 prefix and a single high coefficient.
This excludes only this one-coefficient repair family, not arbitrary junctions. -/
namespace V3BackwardCompatibility
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem fixed_prefix_high_no_ten_splices (J : Nat → List Nat) (c : Nat)
    (hc : 10≤c)
    (hstart : J 0=(U 1).take 18++[c,6,4,11,4,5])
    (hb : ∀ i<10, ∀ x∈J i, x≤18)
    (hs : ∀ i<10,
      mwNextJ 10 (B (1+i)) (U (1+i)) (J i) (V (1+i)) (C (1+i)) =
        U (1+i+1) ++ (J (i+1) ++ V (1+i+1))) : False := by
  have hpred := high_predecessor_ten_splices 1 J ((U 1).take 18) c (by decide) hc hstart hb hs
  have hin := hand_coupled_actual_carries.1
  have hc15 : c=15 := by rw [hin] at hpred; omega
  have h0 : J 0=coupledJ 0 := by
    rw [hc15] at hstart
    exact hstart.trans hand_coupled_initial.symm
  have hbounds : ∀ i : Fin 10, (coupledJ i.val).all (fun v => decide (v≤18))=true := by
    decide +kernel
  have htrace : ∀ i, i≤9 → J i=coupledJ i := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
      intro hi
      have hib : i<9 := by omega
      have hcur := hs i (by omega)
      rw [ih (by omega)] at hcur
      have hbj : ∀ v∈coupledJ i, v≤18 := by
        intro v hv
        exact of_decide_eq_true (List.all_eq_true.mp (hbounds ⟨i,by omega⟩) v hv)
      have hraw := (edge_iff_junction (1+i) (coupledJ i) (coupledJ (i+1)) hbj).mp
        (hand_coupled_nine_edges ⟨i,hib⟩)
      have hraw' : mwNextJ 10 (B (1+i)) (U (1+i)) (coupledJ i) (V (1+i)) (C (1+i)) =
          U (1+i+1) ++ (coupledJ (i+1) ++ V (1+i+1)) := by
        simpa only [rp_succ,rp_zero,List.append_nil] using hraw
      exact (List.append_left_inj (V (1+i+1))).mp
        ((List.append_right_inj (U (1+i+1))).mp (hcur.symm.trans hraw'))
  have hlast := hs 9 (by decide)
  rw [htrace 9 (by decide)] at hlast
  exact hand_coupled_phase10_no_splice (J 10) hlast

#print axioms fixed_prefix_high_no_ten_splices
end V3BackwardCompatibility
