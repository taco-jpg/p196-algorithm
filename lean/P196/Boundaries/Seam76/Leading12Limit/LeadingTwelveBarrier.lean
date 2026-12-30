import P196.Boundaries.Seam76.Leading12Limit.LeadingTwelveLate

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

/-- No six original edges10..15 can follow the actual leading12 phase7
normalization along these complete successor words. The hypotheses are the
original checkers themselves; they supply every intermediate coefficient
bound. The right remainder is arbitrary and no width is imposed. -/
theorem leading12_no_six_original_edges (Z Y : List Nat) (hZ : ∀ x ∈ Z, x≤18) :
    let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (12 :: Z)))
    let Q11 := nextSeam 10 Q10
    let Q12 := oddNineOut Q11
    let Q13 := nextSeam 12 Q12
    let Q14 := oddThirteenOut Q13
    ¬ (mwedgeOK 10 (localEdge 10 Q10 Q11)=true ∧
       mwedgeOK 10 (localEdge 11 Q11 Q12)=true ∧
       mwedgeOK 10 (localEdge 12 Q12 Q13)=true ∧
       mwedgeOK 10 (localEdge 13 Q13 Q14)=true ∧
       mwedgeOK 10 (localEdge 14 Q14 (nextSeam 14 Q14))=true ∧
       mwedgeOK 10 (localEdge 15 (nextSeam 14 Q14) Y)=true) := by
  let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 (12 :: Z)))
  let Q11 := nextSeam 10 Q10
  let Q12 := oddNineOut Q11
  let Q13 := nextSeam 12 Q12
  let Q14 := oddThirteenOut Q13
  dsimp only
  rintro ⟨h10,h11,h12,h13,h14,h15⟩
  have b10 := ((accepted_iff_nextSeam 10 (by decide) _ _).mp h10).1.1
  have b11 := ((accepted_iff_nextSeam 11 (by decide) _ _).mp h11).1.1
  have b12 := ((accepted_iff_nextSeam 12 (by decide) _ _).mp h12).1.1
  have b13 := ((accepted_iff_nextSeam 13 (by decide) _ _).mp h13).1.1
  have b14 := ((accepted_iff_nextSeam 14 (by decide) _ _).mp h14).1.1
  change ∀ x ∈ Q10, x≤18 at b10
  change ∀ x ∈ Q11, x≤18 at b11
  change ∀ x ∈ Q12, x≤18 at b12
  change ∀ x ∈ Q13, x≤18 at b13
  change ∀ x ∈ Q14, x≤18 at b14
  have s10 := leading12_phase10_prefix Z hZ
  have s11 := leading12_phase11_prefix Q10 b10 s10
  have s12 := leading12_phase12_prefix Q11 b11 s11
  have s13 := leading12_phase13_prefix Q12 b12 s12
  have s14 := leading12_phase14_prefix Q13 b13 s13
  obtain ⟨A,a,ha,hform⟩ := leading12_phase15_prefix Q14 b14 s14
  change mwedgeOK 10 (localEdge 15 (nextSeam 14 Q14) Y)=true at h15
  rw [hform] at h15
  have hmem := N76MovingCutPhysical.accepted_left_cut ⟨1,by decide⟩ a A Y h15
  have heq : a=11 := congrArg Prod.fst (List.mem_singleton.mp hmem)
  omega

#print axioms leading12_no_six_original_edges

end N76FlexibleCaps
