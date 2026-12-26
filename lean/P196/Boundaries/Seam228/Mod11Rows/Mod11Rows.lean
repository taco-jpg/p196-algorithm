import P196.Boundaries.Seam228.CycleLift.PhaseRows
import P196.Boundaries.Seam76.AssemblyMod11.Filters
import P196.Boundaries.Seam152.CycleLift.Quotient

/-! Actual N228 transport of the existing38 charge cases. Only their phase
index bounds are newly checked; all charge calculations are imported.
Each independently indexed lap uses its nonclosing edges0 through74. -/
namespace N228Construction.Mod11

open Agent2Exterior MovingWall N76AssemblyMod11 N76CycleLift

set_option Elab.async false

/-- A finite index certificate only: no charge arithmetic is recomputed. -/
theorem first_cases_nonclosing :
    firstCases.all (fun c => decide (c.start + 1 < 75 ∧ c.target < 75)) = true := by
  decide +kernel

private theorem base_row_bounds (t r : Nat) (hm : (t, r) ∈ seamTable) :
    t < 75 ∧ r < 11 := by
  rw [← first_cases_table] at hm
  obtain ⟨c, hc, he⟩ := List.mem_map.mp hm
  have hb : c.start + 1 < 75 ∧ c.target < 75 :=
    of_decide_eq_true (List.all_eq_true.mp first_cases_nonclosing c hc)
  have hv := case_valid_of_checked first_cases_checked hc
  have ht : c.target = t := congrArg Prod.fst he
  have hr : c.residue = r := congrArg Prod.snd he
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, hres, _⟩
  simpa only [ht, hr] using And.intro hb.2 hres

/-- The existing38 residues hold on all three independently indexed laps.
The local prefixes omit75,151,227; no false closing edge is requested. -/
theorem first228_three_lap_charge_rows (Q : Nat → List Nat)
    (hE : First228 Q) (hW : Width18 Q) (j : Fin 3)
    (t r : Nat) (hm : (t, r) ∈ seamTable) :
    alternatingSum (Q (t + 76 * j.val)) % 11 = r := by
  let R := fun s => Q (s + 76 * j.val)
  have hj := j.isLt
  have hwidth : ∀ s, s < 76 → (R s).length = 18 := by
    intro s hs
    exact hW (s + 76 * j.val) (by omega)
  have hprefix : ∀ s, s < 75 → mwedgeOK 10 (edge R s) = true := by
    intro s hs
    have hu : s + 76 * j.val < 228 := by omega
    have hun : s + 76 * j.val + 1 < 228 := by omega
    have hq := first228_seams_bounded Q hE (s + 76 * j.val) hu
    have he : mwedgeOK 10 (localEdge (s + 76 * j.val)
        (Q (s + 76 * j.val)) (Q (s + 76 * j.val + 1))) = true := by
      simpa only [edge228, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hun] using
        hE (s + 76 * j.val) hu
    have hc := (N76Fixture.localEdge_mod76 _ _ hq (s + 76 * j.val) (by omega)).mp he
    have hmod : (s + 76 * j.val) % 76 = s := by omega
    have hs0 : s < 76 := by omega
    have hs1 : s + 1 < 76 := by omega
    have hadd : s + 76 * j.val + 1 = s + 1 + 76 * j.val := by omega
    simpa only [edge, localEdge, R, Nat.mod_eq_of_lt hs0,
      Nat.mod_eq_of_lt hs1, hmod, hadd] using hc
  rw [← first_cases_table] at hm
  obtain ⟨c, hc, heq⟩ := List.mem_map.mp hm
  have hv := case_valid_of_checked first_cases_checked hc
  have hi : c.start + 1 < 75 ∧ c.target < 75 :=
    of_decide_eq_true (List.all_eq_true.mp first_cases_nonclosing c hc)
  have hv75 : CaseValid 75 c := ⟨by omega, hi.1, hi.2, hv.2.2.2⟩
  have hresult := checked_case_filter 75 c hv75 R hwidth hprefix
  have htarget : c.target = t := congrArg Prod.fst heq
  have hresidue : c.residue = r := congrArg Prod.snd heq
  have hlt : c.target < 76 := by omega
  rw [Nat.mod_eq_of_lt hlt] at hresult
  simpa only [R, htarget, hresidue] using hresult

/-- Generated from the established table, not a new handwritten charge list. -/
def gateTable228 : List (Nat × Nat) :=
  (List.range 3).flatMap (fun j => seamTable.map (fun p => (p.1 + 76 * j, p.2)))

theorem gateTable228_length : gateTable228.length = 114 := by
  decide +kernel

/-- Exactly the phases1 or2 mod4 below228, in increasing order. -/
theorem gateTable228_phase_coverage : gateTable228.map Prod.fst =
    (List.range 228).filter (fun t => t % 4 == 1 || t % 4 == 2) := by
  decide +kernel

private theorem row_origin (t r : Nat) (hm : (t, r) ∈ gateTable228) :
    ∃ j : Fin 3, ∃ s, (s, r) ∈ seamTable ∧ t = s + 76 * j.val := by
  obtain ⟨j, hj, hr⟩ := List.mem_flatMap.mp hm
  obtain ⟨⟨s, v⟩, hs, heq⟩ := List.mem_map.mp hr
  have ht : s + 76 * j = t := congrArg Prod.fst heq
  have hv : v = r := congrArg Prod.snd heq
  exact ⟨⟨j, List.mem_range.mp hj⟩, s, by simpa only [hv] using hs, ht.symm⟩

theorem gateTable228_row_bounds (t r : Nat) (hm : (t, r) ∈ gateTable228) :
    t < 228 ∧ r < 11 := by
  obtain ⟨j, s, hs, ht⟩ := row_origin t r hm
  have hb := base_row_bounds s r hs
  have hj := j.isLt
  exact ⟨by omega, hb.2⟩

theorem first228_mod11_residue (Q : Nat → List Nat)
    (hE : First228 Q) (hW : Width18 Q)
    (t r : Nat) (hm : (t, r) ∈ gateTable228) :
    alternatingSum (Q t) % 11 = r := by
  obtain ⟨j, s, hs, rfl⟩ := row_origin t r hm
  exact first228_three_lap_charge_rows Q hE hW j s r hs

/-- One canonical quotient assignment satisfies all114 necessary rows.
The established width18 quotient bounds are reused without a scalar reproof. -/
theorem first228_mod11_affine_rows (Q : Nat → List Nat)
    (hE : First228 Q) (hW : Width18 Q)
    (t r : Nat) (hm : (t, r) ∈ gateTable228) :
    (-15 : Int) ≤ alternatingSum (Q t) / 11 ∧
      alternatingSum (Q t) / 11 ≤ 14 ∧
      alternatingSum (Q t) - r - 11 * (alternatingSum (Q t) / 11) = 0 := by
  have ht := (gateTable228_row_bounds t r hm).1
  have hq := N152Audit.charge18_quotient_bounds (Q t) (hW t ht)
    (first228_seams_bounded Q hE t ht)
  have hr := first228_mod11_residue Q hE hW t r hm
  exact ⟨hq.1, hq.2, by omega⟩

#print axioms first_cases_nonclosing
#print axioms first228_three_lap_charge_rows
#print axioms gateTable228_length
#print axioms gateTable228_phase_coverage
#print axioms gateTable228_row_bounds
#print axioms first228_mod11_residue
#print axioms first228_mod11_affine_rows
end N228Construction.Mod11
