import P196.DigitCarry.Flux.CentreBoundaryFlux.Temporal
import P196.DigitCarry.Flux.CentreBoundaryFlux.Successor

/-! Public ordinary-orbit boundary constraints. All coefficient words,
midpoints, output digits, and carries come from the actual decimal orbit.
The exterior and return premises are literal coefficient equalities. -/

namespace PaperCentreBoundaryFlux

open MovingCorridorFlux PaperBulkLinearCharges Agent120.Neutral LatticeBand

theorem exteriorAccum_eq_weightedFlux (r N : Nat) :
    exteriorAccum r N=weightedFlux (fun t=>exteriorSource t r) N := by
  induction N with
  | zero => rfl
  | succ N ih => rw [exteriorAccum,weightedFlux,ih]

theorem actual_exterior_laps (seed L k : Nat)
    (he : ∀ t,t≤192*k → Rec2Exterior (orbitPairs 10 seed t) t L)
    (hcut : ∀ t,t<192*k → L<halfLength (orbitPairs 10 seed t)-1) :
    Cong 9 (weightedFlux (orbitLower seed L) (192*k)) 0 := by
  have hh : Cong 9 (weightedFlux (orbitLower seed L) (192*k))
      (weightedFlux (fun t=>exteriorSource t (L-11)) (192*k)) := by
    apply weightedFlux_congr
    intro t ht
    exact actual_orbit_exterior_source seed t L (he t (by omega)) (he (t+1) (by omega)) (hcut t ht)
  rw [←exteriorAccum_eq_weightedFlux] at hh
  exact hh.trans (exterior_192_laps (L-11) k)

theorem returned_central_flux (seed L k : Nat) (hL : 2≤L)
    (he : ∀ t,t≤192*k → Rec2Exterior (orbitPairs 10 seed t) t L)
    (hcut : ∀ t,t<192*k → L<halfLength (orbitPairs 10 seed t)-1)
    (hr : CentreReturn (orbitPairs 10 seed 0) (orbitPairs 10 seed (192*k)) 0 (L-11) L k) :
    Cong 9 (weightedFlux (orbitCentral seed) (192*k)) 0 := by
  have hc := returned_charge _ _ 0 (L-11) L k hr
  have hc9 : Cong 9 (orbitCharge seed L (192*k)) (orbitCharge seed L 0) :=
    Int.dvd_trans (by decide : (9:Int)∣99) hc
  have ht := ordinary_decimal_trace seed L (192*k) hL hcut
  have hpower := (doubling192_laps k).mul_right (orbitCharge seed L 0)
  simp only [Int.one_mul] at hpower
  have hsource := actual_exterior_laps seed L k he hcut
  have hh := hc9.symm.trans (ht.trans (((hpower.add hsource).add
    (Cong.refl 9 (weightedFlux (orbitCentral seed) (192*k))))))
  simp only [Int.add_zero] at hh
  have hb := hh.sub (Cong.refl 9 (orbitCharge seed L 0))
  have hz : orbitCharge seed L 0+weightedFlux (orbitCentral seed) (192*k)-orbitCharge seed L 0=
      weightedFlux (orbitCentral seed) (192*k) := by omega
  rw [Int.sub_self,hz] at hb
  exact hb.symm

theorem returned_boundary_flux99 (seed L k : Nat) (hk : 0<k)
    (he : ∀ t,t<192*k → Rec2Exterior (orbitPairs 10 seed t) t L)
    (hcut : ∀ t,t<192*k → L<halfLength (orbitPairs 10 seed t)-1)
    (hr : CentreReturn (orbitPairs 10 seed 0) (orbitPairs 10 seed (192*k)) 0 (L-11) L k) :
    Cong 99 (mixedFlux (orbitBoundary seed L) (192*k)) (-54*orbitCharge seed L 0) := by
  have hc := returned_charge _ _ 0 (L-11) L k hr
  change Cong 99 (orbitCharge seed L (192*k)) (orbitCharge seed L 0) at hc
  have ht := ordinary_rec2_trace seed L (192*k) he hcut
  have hf := ((alternating_factor192_laps k hk).mul_right (orbitCharge seed L 0)).add
    (Cong.refl 99 (mixedFlux (orbitBoundary seed L) (192*k)))
  have hh := (hc.symm.trans (ht.trans hf)).sub (Cong.refl 99 (55*orbitCharge seed L 0))
  have he1 : orbitCharge seed L 0-55*orbitCharge seed L 0=-54*orbitCharge seed L 0 := by omega
  have he2 : 55*orbitCharge seed L 0+mixedFlux (orbitBoundary seed L) (192*k)-55*orbitCharge seed L 0=
      mixedFlux (orbitBoundary seed L) (192*k) := by omega
  rw [he1,he2] at hh
  exact hh.symm

/-- A genuine returned central suffix against the phase-eight exterior.
The return may occur at any initially unspecified positive ordinary time. -/
structure Rec2OrbitReturn (seed L T k : Nat) : Prop where
  positive : 0<T
  phase : T%8=0
  cut : 13≤L
  exterior : ∀ t,t≤T → Rec2Exterior (orbitPairs 10 seed t) t L
  midpoint : ∀ t,t<T → L<halfLength (orbitPairs 10 seed t)-1
  returned : CentreReturn (orbitPairs 10 seed 0) (orbitPairs 10 seed T) 0 (L-11) L k

/-- The source's complete rec2 necessary condition, with the return time,
the modulus99 boundary balance, and the modulus9 central-source sum. -/
theorem rec2_central_constraint (seed L T k : Nat) (h : Rec2OrbitReturn seed L T k) :
    T=192*k ∧ 0<k ∧
    Cong 99 (mixedFlux (orbitBoundary seed L) T) (-54*orbitCharge seed L 0) ∧
    (9:Int)∣prefixSum (fun t=>(2:Int)^(T-1-t)*orbitCentral seed t) T := by
  have hT := rec2_return_time seed L T 0 (L-11) k h.phase
    (fun u hu=>h.exterior u (by omega)) h.midpoint h.returned
  have hk : 0<k := by have hp:=h.positive; omega
  refine ⟨hT,hk,?_,?_⟩
  · rw [hT]
    apply returned_boundary_flux99 seed L k hk
    · intro t ht; exact h.exterior t (by omega)
    · intro t ht; exact h.midpoint t (by omega)
    · simpa only [hT] using h.returned
  · rw [hT,←weightedFlux_eq_sum]
    apply (cong_zero_iff 9 _).mp
    apply returned_central_flux seed L k (by have hc:=h.cut; omega)
    · intro t ht; exact h.exterior t (by omega)
    · intro t ht; exact h.midpoint t (by omega)
    · simpa only [hT] using h.returned

theorem returned_total_boundary_mod9 (seed L T k : Nat) (h : Rec2OrbitReturn seed L T k) :
    Cong 9 (mixedFlux (orbitBoundary seed L) T) 0 := by
  have hh := (rec2_central_constraint seed L T k h).2.2.1
  have h9 : Cong 9 (mixedFlux (orbitBoundary seed L) T) (-54*orbitCharge seed L 0) :=
    Int.dvd_trans (by decide : (9:Int)∣99) hh
  have hz : Cong 9 (-54*orbitCharge seed L 0) 0 := by
    unfold Cong
    exact ⟨-6*orbitCharge seed L 0,by omega⟩
  exact h9.trans hz

end PaperCentreBoundaryFlux

#print axioms PaperCentreBoundaryFlux.weighted_zero_window
#print axioms PaperCentreBoundaryFlux.weighted_one_window
#print axioms PaperCentreBoundaryFlux.lower_boundary_source
#print axioms PaperCentreBoundaryFlux.even_new_midpoint
#print axioms PaperCentreBoundaryFlux.even_output_midpoint
#print axioms PaperCentreBoundaryFlux.physical_zero_flux
#print axioms PaperCentreBoundaryFlux.physical_one_flux
#print axioms PaperCentreBoundaryFlux.ordinary_step_flux
#print axioms PaperCentreBoundaryFlux.physical_central_mod9
#print axioms PaperCentreBoundaryFlux.ordinary_decimal_flux
#print axioms PaperCentreBoundaryFlux.ordinary_decimal_trace
#print axioms PaperCentreBoundaryFlux.physical_low_quotient
#print axioms PaperCentreBoundaryFlux.physical_descending_quotient
#print axioms PaperCentreBoundaryFlux.physical_outer_overflow
#print axioms PaperCentreBoundaryFlux.rec2_cyclic_carries
#print axioms PaperCentreBoundaryFlux.rec2_carry_quotients
#print axioms PaperCentreBoundaryFlux.rec2_carries_unique
#print axioms PaperCentreBoundaryFlux.rec2_three_anchor
#print axioms PaperCentreBoundaryFlux.rec2_initial_charge_zero
#print axioms PaperCentreBoundaryFlux.rec2_window_charge_zero
#print axioms PaperCentreBoundaryFlux.rec2_rotated_charge_zero
#print axioms PaperCentreBoundaryFlux.exterior_accum_shift
#print axioms PaperCentreBoundaryFlux.exterior_24_laps
#print axioms PaperCentreBoundaryFlux.exterior_192_laps
#print axioms PaperCentreBoundaryFlux.physical_ascending_rec2
#print axioms PaperCentreBoundaryFlux.physical_descending_rec2
#print axioms PaperCentreBoundaryFlux.actual_exterior_carries
#print axioms PaperCentreBoundaryFlux.actual_exterior_source
#print axioms PaperCentreBoundaryFlux.decimal_periods_mod99
#print axioms PaperCentreBoundaryFlux.rec2_rotated_runs_zero
#print axioms PaperCentreBoundaryFlux.returned_charge
#print axioms PaperCentreBoundaryFlux.actual_orbit_clock
#print axioms PaperCentreBoundaryFlux.orbit_pair_length_step
#print axioms PaperCentreBoundaryFlux.alternating_length_growth
#print axioms PaperCentreBoundaryFlux.rec2_return_time
#print axioms PaperCentreBoundaryFlux.ordinary_rec2_recurrence
#print axioms PaperCentreBoundaryFlux.ordinary_rec2_trace
#print axioms PaperCentreBoundaryFlux.alternating_factor192_laps
#print axioms PaperCentreBoundaryFlux.doubling192_laps
#print axioms PaperCentreBoundaryFlux.mixedFlux_mod9
#print axioms PaperCentreBoundaryFlux.weightedFlux_eq_sum
#print axioms PaperCentreBoundaryFlux.actual_exterior_laps
#print axioms PaperCentreBoundaryFlux.returned_central_flux
#print axioms PaperCentreBoundaryFlux.returned_boundary_flux99
#print axioms PaperCentreBoundaryFlux.rec2_central_constraint
#print axioms PaperCentreBoundaryFlux.returned_total_boundary_mod9

#print axioms PaperCentreBoundaryFlux.orbit_pair_step
#print axioms PaperCentreBoundaryFlux.rec2_carry_signature
#print axioms PaperCentreBoundaryFlux.physical_zero_signature
#print axioms PaperCentreBoundaryFlux.physical_one_signature
#print axioms PaperCentreBoundaryFlux.actual_exterior_source_next
#print axioms PaperCentreBoundaryFlux.actual_orbit_exterior_source
