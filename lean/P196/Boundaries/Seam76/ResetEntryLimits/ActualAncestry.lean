import P196.Boundaries.Seam76.ResetEntryLimits.TailPorts
import P196.Boundaries.Seam76.ResetEntryLimits.OriginalProjection

namespace N76FlexibleCaps.Reset9Ancestry
open Agent120.Neutral MovingWall N76CycleLift N76Construction
open N76FlexibleCaps.Reset037Backward

set_option Elab.async false

/-- Any original phase6 predecessor of this suffix forces a nonzero actual
normalization exit in the preceding complete target prefix. -/
theorem phase6_suffix9_prefix_ne_zero (Q A : List Nat)
    (he : mwedgeOK 10 (localEdge 6 Q (A ++ [9,3,7,7]))=true) :
    (norm 10 A 0).2≠0 := by
  obtain ⟨P,a,b,c,d,hQ,hlen,hbound,hprefix,hrows⟩ := phase6_projection Q A 9 he
  have hP : ∀ x ∈ P, x ≤ 18 := by
    intro x hx
    exact hbound x (List.mem_append_left _ hx)
  have ha : a ≤ 18 := hbound a (by simp)
  have hb : b ≤ 18 := hbound b (by simp)
  have hc : c ≤ 18 := hbound c (by simp)
  have hd : d ≤ 18 := hbound d (by simp)
  have hl := norm_carry_le_one 10 (by decide) P 0 hP (by decide)
  simp only [projectionRows,List.cons.injEq,and_true] at hrows
  obtain ⟨ha9,hl0,hk1⟩ := tail_scalar_ports a b c d (norm 10 P 0).2
    ha hb hc hd hl hrows.1 hrows.2.1 hrows.2.2.1 hrows.2.2.2
  have hk : projectionHighCarry a b c d=1 := hk1
  unfold projectionPrefix projectionHighPrefix at hprefix
  rw [hk,ha9,hl0] at hprefix
  change ninePrefix P=A++[9] at hprefix
  exact nine_prefix_not_zero P A hP hl0 hprefix

/-- The actual prefix carry required by the conditional9 construction would
instead be1 in every bounded original phase6 target of its precise shape. -/
theorem conditional9_ancestry_forces_one (Q U : List Nat)
    (hU : ∀ x ∈ U, x ≤ 18)
    (he : mwedgeOK 10 (localEdge 6 Q
      ([8,16] ++ ((10 :: U) ++ [9,3,7]) ++ [7]))=true) :
    (norm 10 (10 :: U) 1).2=1 := by
  have he' : mwedgeOK 10 (localEdge 6 Q
      (([8,16] ++ (10 :: U)) ++ [9,3,7,7]))=true := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
  have hn := phase6_suffix9_prefix_ne_zero Q ([8,16] ++ (10 :: U)) he'
  have hn' : (norm 10 (10 :: U) 1).2≠0 := by
    simpa [norm] using hn
  have hA : ∀ x ∈ 10 :: U, x ≤ 18 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · decide
    · exact hU x hx
  have hc := norm_carry_le_one 10 (by decide) (10 :: U) 1 hA (by decide)
  omega

/-- The conditional9 source family has no original phase6 predecessor when
its defining actual zero-prefix-exit premise holds. -/
theorem conditional9_no_phase6_predecessor (Q U : List Nat)
    (hzero : (norm 10 (10 :: U) 1).2=0) :
    mwedgeOK 10 (localEdge 6 Q
      ([8,16] ++ ((10 :: U) ++ [9,3,7]) ++ [7]))≠true := by
  intro he
  have he' : mwedgeOK 10 (localEdge 6 Q
      (([8,16] ++ (10 :: U)) ++ [9,3,7,7]))=true := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
  have hn := phase6_suffix9_prefix_ne_zero Q ([8,16] ++ (10 :: U)) he'
  apply hn
  simpa [norm] using hzero

#print axioms phase6_suffix9_prefix_ne_zero
#print axioms conditional9_ancestry_forces_one
#print axioms conditional9_no_phase6_predecessor
end N76FlexibleCaps.Reset9Ancestry
