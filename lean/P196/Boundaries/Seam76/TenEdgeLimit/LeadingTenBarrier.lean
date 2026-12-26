import P196.Boundaries.Seam76.TenEdgeLimit.LeadingTenCoupling
import P196.Boundaries.Seam76.MovingCutPorts.PhysicalLeft

namespace N76FlexibleCaps

open Agent120.Neutral MovingWall N76CycleLift N76Construction

set_option Elab.async false

/-- The positive eight-edge family has an exact phase15 source head between8
and10. The stronger coupled-prefix calculation is independent of its width. -/
theorem tail5nine_phase15_prefix (B : List Nat) (hB : ∀ x ∈ B, x≤18) :
    let K := tail5RepairMiddle (B ++ [3,9])
    let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 K))
    let Q13 := nextSeam 12 (oddNineOut (nextSeam 10 Q10))
    let Q14 := oddThirteenOut Q13
    ∃ A a, 8≤a ∧ a≤10 ∧ nextSeam 14 Q14=a :: A := by
  let Z := B ++ [3,9,10,4]
  let K := tail5RepairMiddle (B ++ [3,9])
  let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 K))
  let Q11 := nextSeam 10 Q10
  let Q12 := oddNineOut Q11
  let Q13 := nextSeam 12 Q12
  let Q14 := oddThirteenOut Q13
  have hZ : ∀ x ∈ Z, x≤18 := by
    intro x hx
    simp only [Z,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with hx | rfl | rfl | rfl | rfl
    · exact hB x hx
    · decide
    · decide
    · decide
    · decide
  have hK : K=10 :: Z := by simp [K,Z,tail5RepairMiddle,List.append_assoc]
  obtain ⟨h7,h8,h9,h10,h11,h12,h13,h14⟩ := tail5nine_eight_original_edges B hB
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
  obtain ⟨F,q,hq0,hq1,hform⟩ := leading10_phase10_prefix Z hZ
  have hQ10 : Q10=5 :: q :: F := by
    dsimp only [Q10]
    rw [hK]
    exact hform
  have hF : ∀ x ∈ F, x≤18 := by
    intro x hx
    apply b10 x
    rw [hQ10]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  obtain ⟨G,hg⟩ := phase10_prefix5 q F hq0 hq1 hF
  have hQ11 : Q11=11 :: (q-4) :: G := by
    change nextSeam 10 Q10=_
    rw [hQ10,hg]
  have hG : ∀ x ∈ G, x≤18 := by
    intro x hx
    apply b11 x
    rw [hQ11]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  have hcouple := odd11_coupled_prefix (q-4) G (by omega) (by omega) hG
  have hshape : (∃ R, Q12=3 :: R) ∨ (∃ R m, m≤2 ∧ Q12=4 :: m :: R) := by
    dsimp only [Q12]
    rw [hQ11]
    exact hcouple
  obtain ⟨R,h,hh0,hh1,hr⟩ := coupled12_next13_prefix Q12 b12 b13 hshape
  have hQ14 : Q14=h :: R := hr
  have hR : ∀ x ∈ R, x≤18 := by
    intro x hx
    apply b14 x
    rw [hQ14]
    exact List.mem_cons_of_mem _ hx
  obtain ⟨A,ha⟩ := phase14_prefix10to12 h R hh0 hh1 hR
  dsimp only
  change ∃ A a, 8≤a ∧ a≤10 ∧ nextSeam 14 Q14=a :: A
  exact ⟨A,h-2,by omega,by omega,by rw [hQ14,ha]⟩

/-- The existing physical moving-cut table requires phase15 source head11.
Consequently the constructed phase7--14 chain cannot accept any next target.
This excludes this fixed leading10 family, not other source prefixes. -/
theorem tail5nine_no_phase15 (B Z : List Nat) (hB : ∀ x ∈ B, x≤18) :
    let K := tail5RepairMiddle (B ++ [3,9])
    let Q10 := oddNineOut (tailTenOut (tailOutCore 16 5 K))
    let Q13 := nextSeam 12 (oddNineOut (nextSeam 10 Q10))
    let Q14 := oddThirteenOut Q13
    mwedgeOK 10 (localEdge 15 (nextSeam 14 Q14) Z) ≠ true := by
  obtain ⟨A,a,ha0,ha1,hform⟩ := tail5nine_phase15_prefix B hB
  dsimp only at hform ⊢
  rw [hform]
  intro h15
  have hmem := N76MovingCutPhysical.accepted_left_cut ⟨1,by decide⟩ a A Z h15
  have ha : a=11 := congrArg Prod.fst (List.mem_singleton.mp hmem)
  omega

#print axioms tail5nine_phase15_prefix
#print axioms tail5nine_no_phase15

end N76FlexibleCaps
