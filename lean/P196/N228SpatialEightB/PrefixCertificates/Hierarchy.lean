import P196.N228SpatialEightB.PrefixCertificates.Orbit

/-! Iterate the checked physical prefix step without assuming that a
producer's domains are complete. The empty prefix starts the induction;
each succeeding prior-domain inclusion is an explicit proof obligation.
All phases still refer to the same actual closed 228-edge cap trace. -/
namespace N228SpatialEightB.PrefixCertificates

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A finite hierarchy of exact row checks supplies the prior membership
needed at every level. The root-width premise includes the actual next
coefficient used by the final projection. -/
theorem prefix_hierarchy_prior (R : Nat → List Nat) (s d : Nat)
    (ranks : Nat → Nat) (labels : Nat → Nat → Labels)
    (hcap : RightCaps228 R s) (hw : d+1≤(R 0).length)
    (hzero : ∀ t, t<228 → [] ∈ (labels 0 t).prior)
    (hlink : ∀ k, k+1<d → ∀ t, t<228 → ∀ A,
      A ∈ (labels k t).kept → A ∈ (labels (k+1) t).prior)
    (hcheck : ∀ k, k<d → ∀ t, t<228 →
      rowCheckB (actualRow t s) k (ranks k)
        (labels k t) (labels k ((t+1)%228))=true) :
    ∀ k, k<d → ∀ t, t<228 → (R t).take k ∈ (labels k t).prior := by
  intro k
  induction k with
  | zero =>
    intro hk t ht
    simpa only [List.take_zero] using hzero t ht
  | succ k ih =>
    intro hk
    have hkd : k<d := by omega
    have hprev := ih (by omega)
    have hkept := prefix_level_membership R s k (ranks k) (labels k)
      hcap (by omega) hprev (hcheck k hkd)
    intro t ht
    exact hlink k hk t ht ((R t).take (k+1)) (hkept t ht)

/-- The endpoint is the literal retained domain, not merely a potential
equality or a producer-supplied graph vertex. -/
theorem prefix_hierarchy_kept (R : Nat → List Nat) (s d : Nat)
    (ranks : Nat → Nat) (labels : Nat → Nat → Labels)
    (hcap : RightCaps228 R s) (hw : d+1≤(R 0).length)
    (hzero : ∀ t, t<228 → [] ∈ (labels 0 t).prior)
    (hlink : ∀ k, k+1<d → ∀ t, t<228 → ∀ A,
      A ∈ (labels k t).kept → A ∈ (labels (k+1) t).prior)
    (hcheck : ∀ k, k<d → ∀ t, t<228 →
      rowCheckB (actualRow t s) k (ranks k)
        (labels k t) (labels k ((t+1)%228))=true) :
    ∀ k, k<d → ∀ t, t<228 → (R t).take (k+1) ∈ (labels k t).kept := by
  have hp := prefix_hierarchy_prior R s d ranks labels hcap hw hzero hlink hcheck
  intro k hk
  exact prefix_level_membership R s k (ranks k) (labels k) hcap
    (by omega) (hp k (by omega)) (hcheck k hk)

#print axioms prefix_hierarchy_prior
#print axioms prefix_hierarchy_kept
end N228SpatialEightB.PrefixCertificates
