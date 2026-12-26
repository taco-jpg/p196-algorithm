import P196.DigitCarry.Centres.CompanionRuns.Absorption

namespace PaperCompanionRuns

open DecimalDigits FoldedDecimal

def digits2119 (i : Nat) : Nat := ([9,1,1,2][i]?).getD 0
def digits11231 (i : Nat) : Nat := ([1,3,2,1,1][i]?).getD 0

/-- The source's counterexample includes actual canonical digits and
maximal-run growth from2 to3, before its palindromic second successor. -/
theorem growing_center_realization :
    Canonical 2119 digits2119 4 ∧ Canonical 11231 digits11231 5 ∧
    (List.range 4).map (columnSum digits2119 4)=[11,2,2,11] ∧
    (List.range 5).map (columnSum digits11231 5)=[2,4,4,4,2] ∧
    Run (columnSum digits2119 4) 4 2 1 ∧ Run (columnSum digits11231 5) 5 4 1 ∧
    Length (columnSum digits2119 4) 4 2 2 ∧ Length (columnSum digits11231 5) 5 4 3 ∧
    Lychrel196.step 2119=11231 ∧ Lychrel196.step 11231=24442 ∧
    ¬Lychrel196.Palindrome 11231 ∧ Lychrel196.Palindrome 24442 := by
  have hc1 : Canonical 2119 digits2119 4 := by
    refine ⟨by decide,?_,by decide,by decide⟩
    have h : ∀ i : Fin 4, digits2119 i≤9 := by decide
    exact fun i hi => h ⟨i,hi⟩
  have hc2 : Canonical 11231 digits11231 5 := by
    refine ⟨by decide,?_,by decide,by decide⟩
    have h : ∀ i : Fin 5, digits11231 i≤9 := by decide
    exact fun i hi => h ⟨i,hi⟩
  have hr1 : Run (columnSum digits2119 4) 4 2 1 := by
    refine ⟨by decide,?_,Or.inr (by decide)⟩
    intro i hi hj
    have h : i=1 ∨ i=2 := by omega
    rcases h with rfl | rfl <;> decide
  have hr2 : Run (columnSum digits11231 5) 5 4 1 := by
    refine ⟨by decide,?_,Or.inr (by decide)⟩
    intro i hi hj
    have h : i=1 ∨ i=2 ∨ i=3 := by omega
    rcases h with rfl | rfl | rfl <;> decide
  exact ⟨hc1,hc2,by decide,by decide,hr1,hr2,
    run_length _ _ _ _ hr1,run_length _ _ _ _ hr2,growing_center_control⟩

end PaperCompanionRuns
