import P196.BoundaryProfiles.TwoEndedBoundary.Approximation
import P196.BoundaryProfiles.TwoEndedBoundary.Boundary

/-! Product-cylinder closure of the actual finite reverse-add graph.
Input and output prefixes of a common length form a cofinal neighborhood
basis, so no unproved convergence/compactness premise is supplied. -/

namespace PaperTwoEndedBoundary

def ClosedStep (s t : State) : Prop :=
  ∀ K,∃ p q,FiniteStep p q ∧ Prefix s p K ∧ Prefix t q K

theorem finite_step_closed (s t : State) (h : FiniteStep s t) : ClosedStep s t :=
  fun K=>⟨s,t,h,prefix_refl s K,prefix_refl t K⟩

theorem emit_closed (s : State) (r : Nat → Nat) (hr : High (columns s) r) :
    ClosedStep s (emit s r hr) := finite_approximation s r hr

theorem branch_closed (s : State) (tau : Nat) (ht : tau≤1) :
    ClosedStep s (branch s tau ht) := emit_closed s _ _

/-- A reset beyond the requested output window fixes the complete window
for every nearby input and every coherent high carry on that input. -/
theorem regular_modulus (s : State) (hs : Regular s) (K : Nat) :
    ∃ M,∀ (p : State) (r : Nat → Nat) (hr : High (columns p) r),
      Prefix s p M → Prefix (branch s 0 (by decide)) (emit p r hr) K := by
  obtain ⟨J,hJ,hn⟩:=hs K
  refine ⟨J+1,?_⟩
  intro p r hr hp
  have hb:=highCarry_valid (columns s) 0 (columns_bounded s) (by decide)
  have hq:=prefix_columns s p (J+1) hp
  have hcarry:=reset_forces_prefix (columns s) (columns p) (highCarry (columns s) 0) r J
    (columns_bounded s) hb hr (fun i hi=>hq i (by omega)) hn
  exact emit_prefix s p _ r K hb hr (prefix_shrink s p K (J+1) hp (by omega))
    (fun i hi=>hcarry i (by omega))

theorem regular_closed_unique (s t : State) (hs : Regular s) (h : ClosedStep s t) :
    t=branch s 0 (by decide) := by
  apply all_prefix_eq
  intro K
  obtain ⟨M,hM⟩:=regular_modulus s hs K
  obtain ⟨p,q,hpq,hsp,htq⟩:=h (max M K)
  obtain ⟨r,hr,rfl⟩:=finite_step_high p q hpq
  have h1:=hM p r hr (prefix_shrink s p M (max M K) hsp (Nat.le_max_left _ _))
  have h2:=prefix_shrink t (emit p r hr) K (max M K) htq (Nat.le_max_right _ _)
  exact prefix_trans _ _ _ K h2 (prefix_symm _ _ K h1)

theorem unequal_prefix (s t : State) (h : s≠t) : ∃ K,¬Prefix s t K := by
  classical
  apply Classical.byContradiction
  intro hn
  apply h
  apply all_prefix_eq
  intro K
  apply Classical.byContradiction
  intro hp
  exact hn ⟨K,hp⟩

/-- Every candidate graph limit at a singular state equals one of its
two branches. The finite approximant's actual carry at a sufficiently deep
cut chooses the branch; no consistent subsequence is assumed. -/
theorem boundary_closed_exhaustive (s t : State) (hs : Boundary s) (h : ClosedStep s t) :
    t=branch s 0 (by decide) ∨ t=branch s 1 (by decide) := by
  classical
  by_cases h0 : t=branch s 0 (by decide)
  · exact Or.inl h0
  by_cases h1 : t=branch s 1 (by decide)
  · exact Or.inr h1
  obtain ⟨K0,hK0⟩:=unequal_prefix _ _ h0
  obtain ⟨K1,hK1⟩:=unequal_prefix _ _ h1
  obtain ⟨J,hJ⟩:=hs
  let K:=max K0 K1
  let M:=max K J
  have hKM : K≤M := Nat.le_max_left _ _
  have hJM : J≤M := Nat.le_max_right _ _
  obtain ⟨p,q,hpq,hsp,htq⟩:=h M
  obtain ⟨r,hr,rfl⟩:=finite_step_high p q hpq
  let tau:=r M
  have htau : tau≤1:=hr.1 M
  have hb:=highCarry_valid (columns s) tau (columns_bounded s) htau
  have hport : highCarry (columns s) tau M=r M := highCarry_tail (columns s) tau J hJ M hJM
  have hcarry:=backward_agree (columns s) (columns p) (highCarry (columns s) tau) r M
    hb hr (prefix_columns s p M hsp) hport
  have hbranch : Prefix (branch s tau htau) (emit p r hr) K :=
    emit_prefix s p _ r K hb hr (prefix_shrink s p K M hsp hKM)
      (fun i hi=>hcarry i (by omega))
  have ht : Prefix t (branch s tau htau) K := prefix_trans _ _ _ K
    (prefix_shrink t _ K M htq hKM) (prefix_symm _ _ K hbranch)
  have hcases : tau=0 ∨ tau=1 := by omega
  rcases hcases with hz | ho
  · simp only [hz] at ht
    exact False.elim (hK0 (prefix_shrink _ _ K0 K ht (Nat.le_max_left _ _)))
  · simp only [ho] at ht
    exact False.elim (hK1 (prefix_shrink _ _ K1 K ht (Nat.le_max_right _ _)))

theorem closed_step_iff (s t : State) : ClosedStep s t ↔
    t=branch s 0 (by decide) ∨ t=branch s 1 (by decide) := by
  classical
  constructor
  · intro h
    by_cases hs : Boundary s
    · exact boundary_closed_exhaustive s t hs h
    · exact Or.inl (regular_closed_unique s t ((regular_iff s).mpr hs) h)
  · rintro (rfl|rfl)
    · exact branch_closed s 0 (by decide)
    · exact branch_closed s 1 (by decide)

end PaperTwoEndedBoundary
