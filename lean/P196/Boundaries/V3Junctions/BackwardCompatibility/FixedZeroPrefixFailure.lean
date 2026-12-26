import P196.Boundaries.V3Junctions.BackwardCompatibility.HandTwoCoupled

/-! Only the fixed U1.take17 prefix, fifteen cap, and phase3 inlet0 branch
are excluded here. Other prefixes and the inlet1 branch remain outside scope. -/
namespace V3BackwardCompatibility
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem fixed_before_fifteen_zero_no_ten_splices (J : Nat → List Nat) (R : List Nat) (d : Nat)
    (hstart : J 0=(U 1).take 17++[d,15,6,4,11,4,5])
    (hmid : J 2=R++[5,3,12,12,0])
    (hmidcarry : (norm 10 R (mwcU 10 (B 3) (U 3))).2=0)
    (hb : ∀ i<10, ∀ x∈J i, x≤18)
    (hs : ∀ i<10,
      mwNextJ 10 (B (1+i)) (U (1+i)) (J i) (V (1+i)) (C (1+i)) =
        U (1+i+1) ++ (J (i+1) ++ V (1+i+1))) : False := by
  have hd3 := fixed_before_fifteen_zero_branch J R d hstart hmid hmidcarry hb hs
  have h0 : J 0=twoCoupledJ 0 := by
    rw [hd3] at hstart
    exact hstart.trans hand_two_coupled_initial.symm
  have hbounds : ∀ i : Fin 10, (twoCoupledJ i.val).all (fun v => decide (v≤18))=true := by
    decide +kernel
  have htrace : ∀ i, i≤9 → J i=twoCoupledJ i := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
      intro hi
      have hib : i<9 := by omega
      have hcur := hs i (by omega)
      rw [ih (by omega)] at hcur
      have hbj : ∀ v∈twoCoupledJ i, v≤18 := by
        intro v hv
        exact of_decide_eq_true (List.all_eq_true.mp (hbounds ⟨i,by omega⟩) v hv)
      have hraw := (edge_iff_junction (1+i) (twoCoupledJ i) (twoCoupledJ (i+1)) hbj).mp
        (hand_two_coupled_nine_edges ⟨i,hib⟩)
      have hraw' : mwNextJ 10 (B (1+i)) (U (1+i)) (twoCoupledJ i) (V (1+i)) (C (1+i)) =
          U (1+i+1) ++ (twoCoupledJ (i+1) ++ V (1+i+1)) := by
        simpa only [rp_succ,rp_zero,List.append_nil] using hraw
      exact (List.append_left_inj (V (1+i+1))).mp
        ((List.append_right_inj (U (1+i+1))).mp (hcur.symm.trans hraw'))
  have hlast := hs 9 (by decide)
  rw [htrace 9 (by decide)] at hlast
  exact hand_two_coupled_phase10_no_splice (J 10) hlast

#print axioms fixed_before_fifteen_zero_no_ten_splices
end V3BackwardCompatibility
