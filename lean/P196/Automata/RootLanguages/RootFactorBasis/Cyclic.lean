import P196.Automata.RootLanguages.RootFactorBasis.Minimal

/-! Necessary factor exclusions for actual time-closed canonical root
columns, including factors crossing any number of period boundaries. -/

namespace PaperRootFactorBasis

open P196.PaperRootRun

theorem sequence_reach (w : List Bool) (x : Nat→Nat)
    (h : ∀ j,j<w.length → Edge (w.getD j false) (x j) (x (j+1))) :
    Reach w (x 0) (x w.length) := by
  induction w generalizing x with
  | nil => rfl
  | cons b w ih =>
    refine ⟨x 1,by simpa using h 0 (by simp),?_⟩
    have hh := ih (fun j=>x (j+1)) (by
      intro j hj
      simpa [Nat.add_assoc] using h (j+1) (by simp; omega))
    simpa using hh

theorem cyclic_factor_live {p : Nat} {g : Nat→Bool} {x : Nat→Nat}
    (h : CanonicalRootColumn 10 p g x) (s : Nat) (w : List Bool)
    (hf : CyclicFactor p g s w) : Live w := by
  have hp := h.positivePeriod
  have he : ∀ j,j<w.length → Edge (w.getD j false)
      (x ((s+j)%p)) (x ((s+(j+1))%p)) := by
    intro j hj
    refine ⟨?_,?_,?_⟩
    · exact h.coefficients _ (Nat.mod_lt _ hp)
    · exact h.coefficients _ (Nat.mod_lt _ hp)
    · rw [←hf j hj]
      simpa only [Nat.add_assoc] using h.periodic_step (s+j)
  exact ⟨x ((s+0)%p),h.coefficients _ (Nat.mod_lt _ hp),
    x ((s+w.length)%p),h.coefficients _ (Nat.mod_lt _ hp),
    sequence_reach w (fun j=>x ((s+j)%p)) he⟩

theorem canonical_column_avoids_basis {p : Nat} {g : Nat→Bool} {x : Nat→Nat}
    (h : CanonicalRootColumn 10 p g x) (s : Nat) (w : List Bool) (hw : w∈basis) :
    ¬CyclicFactor p g s w := by
  intro hf
  exact ((minimal_iff_basis w).mpr hw).1 (cyclic_factor_live h s w hf)

theorem all_basis_cyclic_forbidden {p : Nat} {g : Nat→Bool} {x : Nat→Nat}
    (h : CanonicalRootColumn 10 p g x) :
    ∀ s,∀ w∈basis,¬CyclicFactor p g s w :=
  fun s w hw=>canonical_column_avoids_basis h s w hw

end PaperRootFactorBasis
