import P196.Direct196Overflow.AZeroTenLayerData

/-!
Exact closure certificate for the retained five empty cases.
Twenty distinct saved closure rows cover all55 case/column obligations.
Each numerical obligation uses ordinary kernel reduction. No external
search result is assumed as a theorem.
-/
namespace Direct196Overflow.AZeroTenLayerStrip
set_option autoImplicit false
set_option Elab.async false

private theorem closed0 : checkRow (savedRow 0) = true := by
  decide +kernel

private theorem closed1 : checkRow (savedRow 1) = true := by
  decide +kernel

private theorem closed2 : checkRow (savedRow 2) = true := by
  decide +kernel

private theorem closed3 : checkRow (savedRow 3) = true := by
  decide +kernel

private theorem closed4 : checkRow (savedRow 4) = true := by
  decide +kernel

private theorem closed5 : checkRow (savedRow 5) = true := by
  decide +kernel

private theorem closed6 : checkRow (savedRow 6) = true := by
  decide +kernel

private theorem closed7 : checkRow (savedRow 7) = true := by
  decide +kernel

private theorem closed8 : checkRow (savedRow 8) = true := by
  decide +kernel

private theorem closed9 : checkRow (savedRow 9) = true := by
  decide +kernel

private theorem closed10 : checkRow (savedRow 10) = true := by
  decide +kernel

private theorem closed11 : checkRow (savedRow 11) = true := by
  decide +kernel

private theorem closed12 : checkRow (savedRow 12) = true := by
  decide +kernel

private theorem closed13 : checkRow (savedRow 13) = true := by
  decide +kernel

private theorem closed14 : checkRow (savedRow 14) = true := by
  decide +kernel

private theorem closed15 : checkRow (savedRow 15) = true := by
  decide +kernel

private theorem closed16 : checkRow (savedRow 16) = true := by
  decide +kernel

private theorem closed17 : checkRow (savedRow 17) = true := by
  decide +kernel

private theorem closed18 : checkRow (savedRow 18) = true := by
  decide +kernel

private theorem closed19 : checkRow (savedRow 19) = true := by
  decide +kernel

private theorem saved_closed (j : Nat) (hj : j < 20) :
    checkRow (savedRow j) = true := by
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 ∨ j = 19 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact closed0
  · exact closed1
  · exact closed2
  · exact closed3
  · exact closed4
  · exact closed5
  · exact closed6
  · exact closed7
  · exact closed8
  · exact closed9
  · exact closed10
  · exact closed11
  · exact closed12
  · exact closed13
  · exact closed14
  · exact closed15
  · exact closed16
  · exact closed17
  · exact closed18
  · exact closed19

private theorem binding4_0 : bindingCheck 4 0 = true := by
  decide +kernel

private theorem binding4_11 : bindingCheck 4 11 = true := by
  decide +kernel

private theorem binding6_11 : bindingCheck 6 11 = true := by
  decide +kernel

private theorem binding7_0 : bindingCheck 7 0 = true := by
  decide +kernel

private theorem binding7_11 : bindingCheck 7 11 = true := by
  decide +kernel

private theorem binding_cases (m b : Nat) (hc : Excluded m b) :
    bindingCheck m b = true := by
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact binding4_0
  · exact binding4_11
  · exact binding6_11
  · exact binding7_0
  · exact binding7_11

/-- All original successors of every retained frontier lie in the next
frontier, with the supplied fixed words and exact Route interval. -/
theorem finite_table_closed (m b : Nat) (hc : Excluded m b)
    (i : Nat) (hi : i < 11) : checkRow (stepRow m b i) = true := by
  have hb := binding_cases m b hc
  unfold bindingCheck at hb
  have hrow : stepRow m b i = savedRow (rowId m b i) ∧ rowId m b i < 20 :=
    of_decide_eq_true ((List.all_eq_true.mp hb) i (List.mem_range.mpr hi))
  rw [hrow.1]
  exact saved_closed (rowId m b i) hrow.2

/-- The shorter empty cases remain empty through the common horizon11. -/
theorem frontier_eleven_empty (m b : Nat) (hc : Excluded m b) :
    frontier m b 11 = [] := by
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rfl

#print axioms finite_table_closed
#print axioms frontier_eleven_empty
end Direct196Overflow.AZeroTenLayerStrip
