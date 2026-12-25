import P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn

/-!
Excluded source draft: scalar necessary restriction for the second-zero branch.
No native compilation, replay, or imported audit is claimed for this file.
The physical projection to these same scalar variables remains a separate caller.
-/

namespace P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Under the original third-column equations and permitted output list,
the original coefficient is ten or eleven; the three smallest listed outputs
are impossible. This is a necessary restriction, not a branch exclusion. -/
theorem zero_third_scalar_restriction
    (x y v w hn kn jn : Nat)
    (hd : ThirdData 7 15 10 1 0 0 x y v w hn kn jn)
    (hw : w ∈ [0, 1, 2, 4, 5, 6, 7, 10, 11, 13, 14, 15, 16]) :
    (x = 10 ∨ x = 11) ∧ w ∈ [4, 5, 6, 7, 10, 11, 13, 14, 15, 16] := by
  rcases hd with ⟨hx, hy, hv, hhn, hkn, hjn, hh, hey, hk, hev, hj, hew⟩
  change y = x % 10 + (x + hn) % 10 at hey
  change v = (y + 1) % 10 + (y + kn) % 10 at hev
  change w = (v + 1) % 10 + (v + jn) % 10 at hew
  have hw_ne_nine : w ≠ 9 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    omega
  have hv_eight : v ≤ 8 := by omega
  have hy_eight : y ≤ 8 := by omega
  have hym : (y + 1) % 10 = y + 1 := Nat.mod_eq_of_lt (by omega)
  have hykm : (y + kn) % 10 = y + kn := Nat.mod_eq_of_lt (by omega)
  have hvm : (v + 1) % 10 = v + 1 := Nat.mod_eq_of_lt (by omega)
  have hvjm : (v + jn) % 10 = v + jn := Nat.mod_eq_of_lt (by omega)
  rw [hym, hykm] at hev
  rw [hvm, hvjm] at hew
  have hx_values : x = 10 ∨ x = 11 := by omega
  have hw_lower : 3 ≤ w := by omega
  refine ⟨hx_values, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
  omega

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn.zero_third_scalar_restriction

end P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn
