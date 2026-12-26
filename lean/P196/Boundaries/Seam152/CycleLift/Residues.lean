import P196.Boundaries.Seam152.CycleLift.Lift
import P196.Boundaries.Seam76.AssemblyMod11.Filters

/-! Necessary residues for genuine modulo152 seams. The existing charge
algebra and tables are imported unchanged. Only nonclosing prefixes are
passed to the old theorem; Q76 is never identified with Q0. -/
namespace N152Audit.Residues

open Agent120.Neutral Agent2Exterior LatticeBand MovingWall
open N76AssemblyMod11 N76CycleLift

private theorem first_case_valid75 (c : ChargeCase) (hc : c ∈ firstCases) :
    CaseValid 75 c := by
  have hv := case_valid_of_checked first_cases_checked hc
  have hm : (c.target, c.residue) ∈ seamTable := by
    rw [← first_cases_table]
    exact List.mem_map_of_mem hc
  have hp : c.target ∈
      (List.range 76).filter (fun t => t % 4 == 1 || t % 4 == 2) := by
    rw [← seam_table_coverage]
    exact List.mem_map_of_mem hm
  have hmod : c.target % 4 = 1 ∨ c.target % 4 = 2 := by
    simpa using (List.mem_filter.mp hp).2
  rcases hv with ⟨hs, hs1, ht, htarget, hsteps, hrest⟩
  refine ⟨?_, ?_, ?_, htarget, hsteps, hrest⟩ <;> omega

private theorem prefix_residues (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 75 → mwedgeOK 10 (edge Q t) = true) :
    ∀ t r, (t, r) ∈ seamTable → alternatingSum (Q t) % 11 = r := by
  intro t r htr
  rw [← first_cases_table] at htr
  obtain ⟨c, hc, heq⟩ := List.mem_map.mp htr
  have hv := first_case_valid75 c hc
  have ht : c.target = t := congrArg Prod.fst heq
  have hr : c.residue = r := congrArg Prod.snd heq
  have hlt : c.target < 76 := by have h := hv.2.2.1; omega
  have hf := checked_case_filter 75 c hv Q hQ hE
  rw [Nat.mod_eq_of_lt hlt] at hf
  simpa only [ht, hr] using hf

/-- The existing 38-entry table constrains both laps separately.
Equal residues do not assert equality of their seam words. -/
theorem first152_two_lap_residues (Q : Nat → List Nat)
    (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true) :
    ∀ t r, (t, r) ∈ seamTable →
      alternatingSum (Q t) % 11 = r ∧
      alternatingSum (Q (t + 76)) % 11 = r := by
  have hfirst : ∀ t, t < 75 → mwedgeOK 10 (edge Q t) = true := by
    intro t ht
    have h0 : t < 76 := by omega
    have h1 : t + 1 < 76 := by omega
    have ha : t < 152 := by omega
    have hb : t + 1 < 152 := by omega
    simpa only [edge, edge152, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hE t ha
  have hsecond : ∀ t, t < 75 →
      mwedgeOK 10 (edge (fun s => Q (s + 76)) t) = true := by
    intro t ht
    have h0 : t < 76 := by omega
    have h1 : t + 1 < 76 := by omega
    have ha : t + 76 < 152 := by omega
    have hb : t + 76 + 1 < 152 := by omega
    have he : mwedgeOK 10
        (localEdge (t + 76) (Q (t + 76)) (Q (t + 76 + 1))) = true := by
      simpa only [edge152, localEdge, Nat.mod_eq_of_lt ha,
        Nat.mod_eq_of_lt hb] using hE (t + 76) ha
    have hl := (localEdge_shift76_variable t (by omega)
      (Q (t + 76)) (Q (t + 76 + 1))
      (first152_seams_bounded Q hE (t + 76) ha)).mp he
    have hh : t + 76 + 1 = t + 1 + 76 := by omega
    simpa only [edge, localEdge, Nat.mod_eq_of_lt h0,
      Nat.mod_eq_of_lt h1, hh] using hl
  have hq0 : ∀ t, t < 76 → (Q t).length = 18 := by
    intro t ht
    exact hQ t (by omega)
  have hq1 : ∀ t, t < 76 → (Q (t + 76)).length = 18 := by
    intro t ht
    exact hQ (t + 76) (by omega)
  intro t r htr
  exact ⟨prefix_residues Q hq0 hfirst t r htr,
    prefix_residues (fun s => Q (s + 76)) hq1 hsecond t r htr⟩

/-- Every published observed-table entry below152 follows from edge152.
No new phase table or charge calculation is used. -/
theorem first152_observed_residues (Q : Nat → List Nat)
    (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true) :
    ∀ t r, (t, r) ∈ observedTable → t < 152 →
      alternatingSum (Q t) % 11 = r := by
  intro t r htr ht
  rw [← all_cases_table] at htr
  obtain ⟨c, hc, heq⟩ := List.mem_map.mp htr
  have hct : c.target = t := congrArg Prod.fst heq
  have hcr : c.residue = r := congrArg Prod.snd heq
  change c ∈ (List.range 6).flatMap copyCases at hc
  obtain ⟨j, _, hjc⟩ := List.mem_flatMap.mp hc
  unfold copyCases at hjc
  obtain ⟨b, hb, hbc⟩ := List.mem_map.mp hjc
  have hbt : b.target + 76 * j = t := by
    have h := congrArg ChargeCase.target hbc
    change b.target + 76 * j = c.target at h
    exact h.trans hct
  have hbr : b.residue = r := by
    have h := congrArg ChargeCase.residue hbc
    change b.residue = c.residue at h
    exact h.trans hcr
  have hj : j = 0 ∨ j = 1 := by omega
  have hmem : (b.target, b.residue) ∈ seamTable := by
    rw [← first_cases_table]
    exact List.mem_map_of_mem hb
  have hf := first152_two_lap_residues Q hQ hE b.target b.residue hmem
  rcases hj with rfl | rfl
  · have hh : b.target = t := by simpa using hbt
    simpa only [hh, hbr] using hf.1
  · have hh : b.target + 76 = t := by simpa using hbt
    simpa only [hh, hbr] using hf.2

#print axioms first152_two_lap_residues
#print axioms first152_observed_residues

end N152Audit.Residues
