import P196.Boundaries.Seam76.AssemblyMod11.Data

/-! Necessary modulo-11 seam conditions for the exact N76 assembly.
Every transition premise is the complete existing moving-wall checker.
No SAT-to-checker implication, accepted edge, cycle, or witness is asserted. -/
namespace N76AssemblyMod11

open Agent120.Neutral Agent2Exterior LatticeBand MovingWall

theorem checked_case_filter (limit : Nat) (c : ChargeCase) (hv : CaseValid limit c)
    (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < limit → mwedgeOK 10 (edge Q t) = true) :
    alternatingSum (Q (c.target % 76)) % 11 = c.residue := by
  rcases hv with ⟨hs, hs1, _, htarget, hsteps, hpal, heven, ha, hk, hodd, hr, hc⟩
  have hz0 : alternatingSum (word (pieces c.start) (Q (c.start % 76)) 4 4) % 11 = 0 := by
    rw [even_word_zero _ _ _ _ hpal heven]
    rfl
  have hz1 : alternatingSum (word (pieces (c.start + 1))
      (Q ((c.start + 1) % 76)) (firstA c) (firstK c)) % 11 = 0 :=
    checked_edge_zero _ _ _ _ _ (hE c.start hs) 4 4 (by decide) (by decide) hz0
  have hz : alternatingSum (word (pieces c.target) (Q (c.target % 76))
      (targetA c) (targetK c)) % 11 = 0 := by
    rcases hsteps with h1 | h2
    · have ht : c.target = c.start + 1 := by omega
      simpa only [targetA, targetK, h1, if_pos rfl, ht] using hz1
    · have hz2 : alternatingSum (word (pieces (c.start + 1 + 1))
          (Q ((c.start + 1 + 1) % 76))
          (advanceA (trims (c.start + 1)) (firstA c))
          (advanceK (trims (c.start + 1)) (firstK c))) % 11 = 0 :=
        checked_edge_zero _ _ _ _ _ (hE (c.start + 1) hs1) (firstA c) (firstK c) ha hk hz1
      have ht : c.target = c.start + 1 + 1 := by omega
      simpa only [targetA, targetK, h2, reduceCtorEq, if_false, ht] using hz2
  exact extract_residue _ _ _ _ _
    (hQ _ (Nat.mod_lt _ (by decide))) hodd hr hc hz

/-- The exact 38-entry table follows from accepted edges 0 through 75.
The seam index is local: its alternating sum starts with a positive sign. -/
theorem seam_residue_filters (Q : Nat → List Nat)
    (hQ : ∀ t, t < 76 → (Q t).length = 18)
    (hE : ∀ t, t < 76 → mwedgeOK 10 (edge Q t) = true) :
    ∀ t r, (t, r) ∈ seamTable → alternatingSum (Q t) % 11 = r := by
  intro t r htr
  rw [← first_cases_table] at htr
  obtain ⟨c, hmem, heq⟩ := List.mem_map.mp htr
  have hv := case_valid_of_checked first_cases_checked hmem
  have hlt : c.target < 76 := hv.2.2.1
  have ht : c.target = t := congrArg Prod.fst heq
  have hr : c.residue = r := congrArg Prod.snd heq
  have hfilter := checked_case_filter 76 c hv Q hQ hE
  rw [Nat.mod_eq_of_lt hlt] at hfilter
  simpa only [ht, hr] using hfilter

end N76AssemblyMod11
