import P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn

/-!
Trace27 fourth-column projection for the literal preceding tuple(15,11,3,1,0,0).
This is a scalar necessity theorem, not a complete-word realization or exclusion.
Status: excluded source draft; actual compilation and replay have not executed.
-/
namespace P196.Actual196NongrowthAdjacency.OuterElevenTrace27FourthScalar

open P196.Actual196NongrowthAdjacency.OuterElevenThirdColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The three same-column reflected-carry equations force this
necessary four-value projection. No future outgoing-mask premise is used. -/
theorem fourth_projection
    (x y v w hn kn jn : Nat)
    (hd : ThirdData 15 11 3 1 0 0 x y v w hn kn jn) :
    x ∈ [9, 10, 11, 14] := by
  rcases hd with ⟨hx, hy, hv, hhn, hkn, hjn, hh, hey, hk, hev, hj, hew⟩
  change y = (x + 1) % 10 + (x + hn) % 10 at hey
  change v = (y + 1) % 10 + (y + kn) % 10 at hev
  have hy9 : y ≤ 9 := by omega
  have hv9 : v ≤ 9 := by omega
  simp only [List.mem_cons, List.mem_singleton]
  by_cases hx9 : x = 9
  · exact Or.inl hx9
  have hx10 : 10 ≤ x := by omega
  have hxm : (x + 1) % 10 = x - 9 := by omega
  have hxnm : (x + hn) % 10 = x + hn - 10 := by omega
  rw [hxm, hxnm] at hey
  by_cases hy_eq9 : y = 9
  · have hx14 : x = 14 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inl hx14)))
  · have hym : (y + 1) % 10 = y + 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hynm : (y + kn) % 10 = y + kn :=
      Nat.mod_eq_of_lt (by omega)
    rw [hym, hynm] at hev
    omega

#print axioms fourth_projection

end P196.Actual196NongrowthAdjacency.OuterElevenTrace27FourthScalar
