import P196.Boundaries.Seam76.MovingCutPorts.N152HeadDomains

/-! Fixed interval export for the already proved20 N152 head domains.
These rows are necessary consequences of actual acceptance, not input pins. -/
namespace N152HeadDomains

open MovingWall N152Audit

def exportedHeadBounds152 : List (Nat × Nat × Nat) :=
  [(7, 8, 8), (15, 11, 11), (22, 6, 15), (30, 0, 9), (37, 8, 8),
   (45, 8, 8), (53, 9, 9), (60, 9, 9), (68, 7, 7), (75, 6, 6),
   (83, 8, 8), (91, 11, 11), (98, 6, 15), (106, 0, 9), (113, 8, 8),
   (121, 8, 8), (129, 9, 9), (136, 9, 9), (144, 7, 7), (151, 6, 6)]

theorem head_bounds_checked : exportedHeadBounds152.all (fun r =>
    exportedHeadTable152.any (fun p => decide
      (p.1 = r.1 ∧ ∀ x ∈ p.2, r.2.1 ≤ x ∧ x ≤ r.2.2))) = true := by
  decide +kernel

theorem exported_head_bounds_length : exportedHeadBounds152.length = 20 := by
  decide +kernel

theorem first152_head_bounds (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t lo hi : Nat) (hm : (t, lo, hi) ∈ exportedHeadBounds152) :
    lo ≤ (Q t).getD 0 0 ∧ (Q t).getD 0 0 ≤ hi := by
  have hc := List.all_eq_true.mp head_bounds_checked (t, lo, hi) hm
  obtain ⟨p, hp, hb⟩ := List.any_eq_true.mp hc
  have hbound : p.1 = t ∧ ∀ x ∈ p.2, lo ≤ x ∧ x ≤ hi := of_decide_eq_true hb
  have hv := first152_head_domains Q hQ hE p.1 p.2 hp
  have hresult := hbound.2 _ hv
  simpa only [hbound.1] using hresult

#print axioms head_bounds_checked
#print axioms exported_head_bounds_length
#print axioms first152_head_bounds

end N152HeadDomains
