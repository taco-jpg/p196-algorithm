import P196.Boundaries.Scalar240.ThirdColumn.ThirdGraph

/-! A thin consequence of the established head and coupled inner domains.
No finite graph, pruning round, cap row, or physical equation is changed. -/
namespace W20ScalarT240
set_option autoImplicit false
set_option Elab.async false

/-- Width three identifies the actual third coefficient with the head.
At original time one the head is11, excluded by the verified coupled domain. -/
theorem caps_width_four (width : Nat) (rows : List (List Nat))
    (h : capsB width rows = true) : 4 ≤ width := by
  have hw := caps_width_three width rows h
  by_cases hfour : 4 ≤ width
  · exact hfour
  have hthree : width = 3 := by omega
  subst width
  have hh := caps_head_bulk_except45 3 rows h 1 (by decide) (by decide)
  change headDigit (rows.getD 1 []) = 11 at hh
  have hz : thirdDigit 3 (rows.getD 1 []) = 11 := by
    simpa only [thirdDigit, headDigit] using hh
  have hd := caps_third_domains 3 rows h 1 (by decide)
  change pairCode (thirdDigit 3 (rows.getD 1 []))
    (penultDigit 3 (rows.getD 1 [])) ∈
      [231,232,234,235,237,316,317,320,321] at hd
  rw [hz] at hd
  have hm := pairCode_mod 11 (penultDigit 3 (rows.getD 1 [])) (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with he | he | he | he | he | he | he | he | he <;> omega

#print axioms caps_width_four
end W20ScalarT240
