import P196.Direct196Overflow.RegularInverse

/-! Language preservation under an exact finite-state quotient. The hypotheses
are the finite successor-class and final-state checks exported by the bounded
NFA reducer. This theorem supplies no unchecked numerical certificate. -/
namespace Direct196Overflow.RegularQuotient
open Direct196Overflow.RegularInverse
universe u v

/-- Every quotient edge lifts from each source state in its class, and every
original edge projects. These two exact conditions preserve all word lengths. -/
theorem accepts_iff
    {Q : Type u} {R : Type v}
    (δ : Q → Nat → Q → Prop) (F : Q → Prop)
    (ε : R → Nat → R → Prop) (G : R → Prop)
    (π : Q → R)
    (hfinal : ∀ q, F q ↔ G (π q))
    (hforward : ∀ q a r, δ q a r → ε (π q) a (π r))
    (hback : ∀ q a z, ε (π q) a z → ∃ r, δ q a r ∧ π r = z)
    (q : Q) (p : List Nat) :
    Accepts δ F q p ↔ Accepts ε G (π q) p := by
  induction p generalizing q with
  | nil =>
      constructor
      · rintro ⟨r, hrun, hf⟩
        change q = r at hrun
        subst r
        exact ⟨π q, rfl, (hfinal q).mp hf⟩
      · rintro ⟨z, hrun, hg⟩
        change π q = z at hrun
        rw [←hrun] at hg
        exact ⟨q, rfl, (hfinal q).mpr hg⟩
  | cons a p ih =>
      constructor
      · rintro ⟨r, ⟨q', hedge, hrun⟩, hf⟩
        obtain ⟨z, hrun', hg⟩ := (ih q').mp ⟨r, hrun, hf⟩
        exact ⟨z, ⟨π q', hforward q a q' hedge, hrun'⟩, hg⟩
      · rintro ⟨z, ⟨q'', hedge, hrun⟩, hg⟩
        obtain ⟨q', hstep, hπ⟩ := hback q a q'' hedge
        have htail : Accepts ε G (π q') p := by
          rw [hπ]
          exact ⟨z, hrun, hg⟩
        obtain ⟨r, hrun', hf⟩ := (ih q').mpr htail
        exact ⟨r, ⟨q', hstep, hrun'⟩, hf⟩

#print axioms accepts_iff
end Direct196Overflow.RegularQuotient
