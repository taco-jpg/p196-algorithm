import P196.BoundaryProfiles.TwoEndedBoundary.Closure

namespace PaperTwoEndedBoundary

open DecimalDigits Lychrel196

/-- Continuity at s tested against the dense ordinary finite graph. -/
def FiniteContinuousAt (s t : State) : Prop :=
  ∀ K,∃ M,∀ p q,FiniteStep p q → Prefix s p M → Prefix t q K

/-- Product-prefix continuity on the regular subspace. -/
def ContinuousOnRegular (F : State → State) : Prop :=
  ∀ s,Regular s → ∀ K,∃ M,∀ p,Regular p → Prefix s p M → Prefix (F s) (F p) K

theorem step_positive (n : Nat) (hn : 0<n) : 0<step n := by
  simp only [step]
  omega

def ExtendsFinite (F : State → State) : Prop :=
  ∀ n,∀ hn : 0<n,F (embed n hn)=embed (step n) (step_positive n hn)

noncomputable def extension (s : State) : State := branch s 0 (by decide)

theorem regular_finite_continuous (s : State) (hs : Regular s) :
    FiniteContinuousAt s (extension s) := by
  intro K
  obtain ⟨M,hM⟩:=regular_modulus s hs K
  refine ⟨M,?_⟩
  intro p q hpq hp
  obtain ⟨r,hr,rfl⟩:=finite_step_high p q hpq
  exact hM p r hr hp

theorem extension_continuous : ContinuousOnRegular extension := by
  intro s hs K
  obtain ⟨M,hM⟩:=regular_modulus s hs K
  refine ⟨M,?_⟩
  intro p _ hp
  exact hM p _ (highCarry_valid _ 0 (columns_bounded p) (by decide)) hp

theorem extension_agrees_finite : ExtendsFinite extension := by
  intro n hn
  have hs:=embed_spec n hn
  have ht:=embed_spec (step n) (step_positive n hn)
  exact (regular_closed_unique _ _ (embedded_regular n _ hs)
    (finite_step_closed _ _ ⟨n,hn,hs,ht⟩)).symm

/-- Continuity against the finite graph forces all graph limits to coincide. -/
theorem finite_continuous_closed_unique (s t u : State)
    (hc : FiniteContinuousAt s t) (hu : ClosedStep s u) : u=t := by
  apply all_prefix_eq
  intro K
  obtain ⟨M,hM⟩:=hc K
  obtain ⟨p,q,hpq,hsp,huq⟩:=hu (max M K)
  have htq:=hM p q hpq (prefix_shrink s p M (max M K) hsp (Nat.le_max_left _ _))
  exact prefix_trans u q t K
    (prefix_shrink u q K (max M K) huq (Nat.le_max_right _ _)) (prefix_symm t q K htq)

theorem no_continuous_boundary (s t : State) (hs : Boundary s) : ¬FiniteContinuousAt s t := by
  intro hc
  have h0:=finite_continuous_closed_unique s t (branch s 0 (by decide)) hc
    (branch_closed s 0 (by decide))
  have h1:=finite_continuous_closed_unique s t (branch s 1 (by decide)) hc
    (branch_closed s 1 (by decide))
  exact branches_distinct s hs (h0.trans h1.symm)

theorem continuous_domain_exact (s : State) :
    (∃ t,FiniteContinuousAt s t) ↔ Regular s := by
  classical
  constructor
  · rintro ⟨t,ht⟩
    apply (regular_iff s).mpr
    intro hs
    exact no_continuous_boundary s t hs ht
  · intro hs
    exact ⟨extension s,regular_finite_continuous s hs⟩

theorem unique_graph_domain_exact (s : State) :
    (∃ t,ClosedStep s t ∧ ∀ u,ClosedStep s u → u=t) ↔ Regular s := by
  constructor
  · rintro ⟨t,_,hu⟩
    apply (regular_iff s).mpr
    intro hs
    have h0:=hu _ (branch_closed s 0 (by decide))
    have h1:=hu _ (branch_closed s 1 (by decide))
    exact branches_distinct s hs (h0.trans h1.symm)
  · intro hs
    exact ⟨branch s 0 (by decide),branch_closed s 0 (by decide),
      fun u hu=>regular_closed_unique s u hs hu⟩

/-- Density and continuity on D prove uniqueness there. The competing
function is unconstrained outside D. -/
theorem unique_continuous_extension (F : State → State)
    (he : ExtendsFinite F) (hc : ContinuousOnRegular F) :
    ∀ s,Regular s → F s=extension s := by
  intro s hs
  apply all_prefix_eq
  intro K
  obtain ⟨M,hM⟩:=hc s hs K
  obtain ⟨N,hN⟩:=extension_continuous s hs K
  obtain ⟨n,hn,hp⟩:=finite_density s (max M N)
  have hr:=embedded_regular n _ (embed_spec n hn)
  have hF:=hM _ hr (prefix_shrink s _ M (max M N) hp (Nat.le_max_left _ _))
  have hE:=hN _ hr (prefix_shrink s _ N (max M N) hp (Nat.le_max_right _ _))
  rw [he n hn] at hF
  rw [extension_agrees_finite n hn] at hE
  exact prefix_trans _ _ _ K hF (prefix_symm _ _ K hE)

theorem embedded_palindrome_iff (n : Nat) (s : State) (hs : Embedded n s) :
    Palindrome n ↔ s.low=s.high := by
  obtain ⟨d,L,hc,rfl⟩:=hs
  have hp:=palindrome_value_iff d L hc.2.1 (Or.inr hc.2.2.1)
  rw [hc.2.2.2] at hp
  rw [hp]
  constructor
  · intro h
    funext i
    dsimp [embedWord]
    by_cases hi : i<L
    · simp only [if_pos hi]
      exact h i hi
    · simp only [if_neg hi]
  · intro h i hi
    have he:=congrFun h i
    simpa only [embedWord,if_pos hi] using he

/-- Every boundary point has exactly two distinct actual graph limits. -/
theorem boundary_graph_exact (s : State) (hs : Boundary s) :
    branch s 0 (by decide)≠branch s 1 (by decide) ∧
      ∀ t,ClosedStep s t ↔ t=branch s 0 (by decide) ∨ t=branch s 1 (by decide) :=
  ⟨branches_distinct s hs,closed_step_iff s⟩

theorem unique_boundary_successor (s : State) (hs : Boundary s) :
    ∃ t,ClosedStep s t ∧ Boundary t ∧
      ∀ u,ClosedStep s u → Boundary u → u=t := by
  refine ⟨selectedBranch s hs,branch_closed s _ _,selected_boundary s hs,?_⟩
  intro u hu hb
  have hj:=boundaryIndex_spec s hs
  rcases (closed_step_iff s u).mp hu with he | he
  · subst u
    have ht:=(boundary_branch_iff s (boundaryIndex s hs) hj 0 (by decide)).mp hb
    have hsel : selectedTau s hs=0 := ht.symm
    simp only [selectedBranch,hsel]
  · subst u
    have ht:=(boundary_branch_iff s (boundaryIndex s hs) hj 1 (by decide)).mp hb
    have hsel : selectedTau s hs=1 := ht.symm
    simp only [selectedBranch,hsel]

/-- The source's infinite trajectory is in the closed ordinary graph at
every step, has no diagonal state, and contains no embedded integer. -/
theorem infinite_closed_boundary_trajectory (s : State) (hs : Boundary s) :
    ∃ z : Nat → State,z 0=s ∧ ∀ t,Boundary (z t) ∧
      (z t).low≠(z t).high ∧ (∀ n,¬Embedded n (z t)) ∧ ClosedStep (z t) (z (t+1)) := by
  obtain ⟨z,h0,hz⟩:=boundary_trajectory s hs
  refine ⟨z,h0,?_⟩
  intro t
  obtain ⟨hb,hn,he,hstep⟩:=hz t
  exact ⟨hb,hn,he,(closed_step_iff _ _).mpr hstep⟩

theorem automatic_infinite_closed_boundary :
    ∃ z : Nat → State,z 0=boundarySeed ∧ ∀ t,Boundary (z t) ∧
      (z t).low≠(z t).high ∧ (∀ n,¬Embedded n (z t)) ∧ ClosedStep (z t) (z (t+1)) :=
  infinite_closed_boundary_trajectory boundarySeed boundarySeed_boundary

end PaperTwoEndedBoundary
