import P196.Certificates.Graphs.FiniteArithmetic.Formulas

/-! REPORT_201 Theorem 201.7, with every finite bound derived and every
arithmetic reduction connected to the executable Boolean decision. -/

namespace PaperFiniteArithmetic

theorem equation_iff_short_path {m d : Nat} (A : Fin m → Fin d → Int) (b : Fin m → Int) :
    (∃ z : Fin d → Nat, image A z=b) ↔
      ∃ vs, Chain (fun p q => edge A p q=true) b vs (fun _ => 0) ∧
        b::vs ⊆ box (bounds A b) ∧ vs.length<boxCount (bounds A b) := by
  constructor
  · intro h
    obtain ⟨vs,hc,hv⟩ := (equation_iff_path A b).mp h
    obtain ⟨ws,hw,hs,hl⟩ := finite_path_bound (box (bounds A b)) hc hv
    exact ⟨ws,hw,hs,by simpa only [box_length] using hl⟩
  · rintro ⟨vs,hc,hv,_⟩
    exact (equation_iff_path A b).mpr ⟨vs,hc,hv⟩

theorem finite_arithmetic_graph {m d : Nat} (A : Fin m → Fin d → Int) (b : Fin m → Int) :
    (box (bounds A b)).Nodup ∧
    (box (bounds A b)).length=boxCount (bounds A b) ∧
    b ∈ box (bounds A b) ∧
    (∀ p q, p ∈ box (bounds A b) → edge A p q=true → q ∈ box (bounds A b)) ∧
    (solveEquations A b=true ↔ ∃ z : Fin d → Nat, image A z=b) ∧
    ((∃ z : Fin d → Nat, image A z=b) →
      ∃ z : Fin d → Nat, image A z=b ∧ ∀ j, z j<2^boxCount (bounds A b)) := by
  exact ⟨box_nodup _,box_length _,initial_in_box A b,
    fun p q hp h => step_stays_in_box A b p q hp ((edge_iff A p q).mp h),
    solveEquations_spec A b,bounded_solution A b⟩

#print axioms mem_choices
#print axioms choices_length
#print axioms choices_nodup
#print axioms mem_intRange
#print axioms intRange_length
#print axioms mem_box
#print axioms box_length
#print axioms box_nodup
#print axioms chain_simple
#print axioms finite_path_bound
#print axioms absMass_ofFn
#print axioms dot_split
#print axioms dot_binary_bounds
#print axioms initial_in_box
#print axioms mem_binaryWords
#print axioms edge_iff
#print axioms step_division_iff
#print axioms step_stays_in_box
#print axioms search_spec
#print axioms search_exact
#print axioms solution_path
#print axioms path_solution
#print axioms equation_iff_path
#print axioms solveEquations_spec
#print axioms bounded_solution
#print axioms inequalities_iff_slack
#print axioms solveInequalities_spec
#print axioms inequalities_bounded_solution
#print axioms strict_inequality
#print axioms negated_inequality
#print axioms dnf_exact
#print axioms solveConjunction_spec
#print axioms solveFormula_spec
#print axioms equation_iff_short_path
#print axioms finite_arithmetic_graph

end PaperFiniteArithmetic
