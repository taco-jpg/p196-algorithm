import P196.Boundaries.Seam152.CycleLift.Residues
import P196.Boundaries.Seam152.CycleLift.Quotient

/-! Exact fixed-P196 table export and physical affine-gate composition.
The existing charge table, actual residue proof, and quotient theorem are
imported. The literal export below is tied to the imported table by the kernel. -/
namespace N152Audit.Gates

open Agent2Exterior MovingWall N76AssemblyMod11

/-- Existing first-lap rows followed by their second-lap phase labels. -/
def gateTable152 : List (Nat × Nat) :=
  seamTable ++ seamTable.map (fun p => (p.1 + 76, p.2))

/-- Literal export for the fixed append-only numerical row interface. -/
def exportedTable152 : List (Nat × Nat) := [
  (1, 0),
  (2, 2),
  (5, 0),
  (6, 1),
  (9, 7),
  (10, 5),
  (13, 1),
  (14, 2),
  (17, 2),
  (18, 5),
  (21, 7),
  (22, 3),
  (25, 8),
  (26, 5),
  (29, 6),
  (30, 2),
  (33, 3),
  (34, 7),
  (37, 2),
  (38, 8),
  (41, 7),
  (42, 5),
  (45, 1),
  (46, 4),
  (49, 9),
  (50, 8),
  (53, 2),
  (54, 4),
  (57, 4),
  (58, 8),
  (61, 9),
  (62, 8),
  (65, 2),
  (66, 5),
  (69, 6),
  (70, 3),
  (73, 5),
  (74, 1),
  (77, 0),
  (78, 2),
  (81, 0),
  (82, 1),
  (85, 7),
  (86, 5),
  (89, 1),
  (90, 2),
  (93, 2),
  (94, 5),
  (97, 7),
  (98, 3),
  (101, 8),
  (102, 5),
  (105, 6),
  (106, 2),
  (109, 3),
  (110, 7),
  (113, 2),
  (114, 8),
  (117, 7),
  (118, 5),
  (121, 1),
  (122, 4),
  (125, 9),
  (126, 8),
  (129, 2),
  (130, 4),
  (133, 4),
  (134, 8),
  (137, 9),
  (138, 8),
  (141, 2),
  (142, 5),
  (145, 6),
  (146, 3),
  (149, 5),
  (150, 1)]

theorem exportedTable152_eq : exportedTable152 = gateTable152 := by
  decide +kernel

theorem exportedTable152_length : exportedTable152.length = 76 := by
  rw [exportedTable152_eq]
  simp only [gateTable152, List.length_append, List.length_map, seam_table_length]

private theorem base_row_bounds (t r : Nat) (hm : (t, r) ∈ seamTable) :
    t < 76 ∧ r < 11 := by
  rw [← first_cases_table] at hm
  obtain ⟨c, hc, heq⟩ := List.mem_map.mp hm
  have hv := case_valid_of_checked first_cases_checked hc
  rcases hv with ⟨_, _, ht, _, _, _, _, _, _, _, hr, _⟩
  have hct : c.target = t := congrArg Prod.fst heq
  have hcr : c.residue = r := congrArg Prod.snd heq
  simpa only [hct, hcr] using And.intro ht hr

private theorem exported_row_cases (t r : Nat)
    (hm : (t, r) ∈ exportedTable152) :
    (t, r) ∈ seamTable ∨ ∃ s, (s, r) ∈ seamTable ∧ t = s + 76 := by
  rw [exportedTable152_eq] at hm
  change (t, r) ∈ seamTable ++ seamTable.map (fun p => (p.1 + 76, p.2)) at hm
  rcases List.mem_append.mp hm with h | h
  · exact Or.inl h
  · obtain ⟨⟨s, v⟩, hs, heq⟩ := List.mem_map.mp h
    have ht : s + 76 = t := congrArg Prod.fst heq
    have hr : v = r := congrArg Prod.snd heq
    exact Or.inr ⟨s, by simpa only [hr] using hs, ht.symm⟩

theorem exportedTable152_row_bounds (t r : Nat)
    (hm : (t, r) ∈ exportedTable152) : t < 152 ∧ r < 11 := by
  rcases exported_row_cases t r hm with h | ⟨s, hs, rfl⟩
  · have hb := base_row_bounds t r h
    exact ⟨by omega, hb.2⟩
  · have hb := base_row_bounds s r hs
    exact ⟨by omega, hb.2⟩

private theorem actual_exported_residue (Q : Nat → List Nat)
    (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t r : Nat) (hm : (t, r) ∈ exportedTable152) :
    alternatingSum (Q t) % 11 = r := by
  rcases exported_row_cases t r hm with h | ⟨s, hs, rfl⟩
  · exact (Residues.first152_two_lap_residues Q hQ hE t r h).1
  · exact (Residues.first152_two_lap_residues Q hQ hE s r hs).2

/-- One explicit quotient assignment satisfies every exported affine row.
Width18 and actual modulo152 acceptance are the only physical premises. -/
theorem first152_affine_gates (Q : Nat → List Nat)
    (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true) :
    ∀ t r, (t, r) ∈ exportedTable152 →
      (-16 : Int) ≤ alternatingSum (Q t) / 11 ∧
      alternatingSum (Q t) / 11 ≤ 16 ∧
      alternatingSum (Q t) - r - 11 * (alternatingSum (Q t) / 11) = 0 := by
  intro t r hm
  have hb := exportedTable152_row_bounds t r hm
  have hmod := actual_exported_residue Q hQ hE t r hm
  obtain ⟨z, hlo, hhi, he⟩ :=
    (residue_iff_original_quotient (Q t) r (hQ t hb.1)
      (first152_seams_bounded Q hE t hb.1) hb.2).mp hmod
  have hz : alternatingSum (Q t) / 11 = z := by omega
  simpa only [hz] using And.intro hlo (And.intro hhi he)

#print axioms exportedTable152_eq
#print axioms exportedTable152_length
#print axioms exportedTable152_row_bounds
#print axioms first152_affine_gates

end N152Audit.Gates
