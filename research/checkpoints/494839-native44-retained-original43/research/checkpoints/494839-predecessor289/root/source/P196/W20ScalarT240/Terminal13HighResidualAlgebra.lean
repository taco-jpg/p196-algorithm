import P196.W20ScalarT240.Terminal13TwelveConditionalInverse

namespace W20ScalarT240.Terminal13HighResidual
open Terminal13TwelveSixth Terminal13TwelveConditional
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def SourceProfile (x a b c v : Nat) : Prop :=
  (x=12 ∧ a=0 ∧ c=1 ∧ v=10) ∨
  (x=13 ∧ a=1 ∧ c=0 ∧ v=15) ∨
  (x=14 ∧ a=0 ∧ b=1 ∧ c=0 ∧ v=10) ∨
  (x=16 ∧ a=1 ∧ c=1 ∧ v=10) ∨
  (x=18 ∧ a=0 ∧ c=0 ∧ v=15)

private theorem twelve : ∀ a b c d : Fin 2,
    c.val=1-a.val →
    (fifth17 12 a.val b.val c.val d.val=10 ∨
      fifth17 12 a.val b.val c.val d.val=15) →
    a.val=0 ∧ c.val=1 ∧ fifth17 12 a.val b.val c.val d.val=10 := by
  decide +kernel

private theorem thirteen : ∀ a b c d : Fin 2,
    c.val=1-a.val →
    (fifth17 13 a.val b.val c.val d.val=10 ∨
      fifth17 13 a.val b.val c.val d.val=15) →
    a.val=1 ∧ c.val=0 ∧ fifth17 13 a.val b.val c.val d.val=15 := by
  decide +kernel

private theorem fourteen : ∀ a b c d : Fin 2,
    a.val=0 → b.val=1 →
    (fifth17 14 a.val b.val c.val d.val=10 ∨
      fifth17 14 a.val b.val c.val d.val=15) →
    c.val=0 ∧ fifth17 14 a.val b.val c.val d.val=10 := by
  decide +kernel

private theorem sixteen : ∀ a b c d : Fin 2,
    a.val=1 → c.val=1 → fifth17 16 a.val b.val c.val d.val=10 := by
  decide +kernel

private theorem seventeen : ∀ a b c d : Fin 2,
    c.val=a.val →
    (fifth17 17 a.val b.val c.val d.val=10 ∨
      fifth17 17 a.val b.val c.val d.val=15) → False := by
  decide +kernel

private theorem eighteen : ∀ a b c d : Fin 2,
    a.val=0 → c.val=0 → fifth17 18 a.val b.val c.val d.val=15 := by
  decide +kernel

theorem residual_projection (x : Nat) (a b c d : Fin 2)
    (cover : x=12 ∨ x=13 ∨ x=14 ∨ x=16 ∨ x=17 ∨ x=18)
    (at14 : x=14 → a.val=0)
    (early : EarlyInverse x a.val b.val c.val)
    (at13 : x=13 → c.val=1-a.val)
    (at18 : x=18 → c.val=0)
    (late : fifth17 x a.val b.val c.val d.val=10 ∨
      fifth17 x a.val b.val c.val d.val=15) :
    SourceProfile x a.val b.val c.val (fifth17 x a.val b.val c.val d.val) := by
  rcases cover with rfl | rfl | rfl | rfl | rfl | rfl
  · obtain ⟨aa,cc,vv⟩ := twelve a b c d (early.2.2.1 rfl) late
    exact Or.inl ⟨rfl,aa,cc,vv⟩
  · obtain ⟨aa,cc,vv⟩ := thirteen a b c d (at13 rfl) late
    exact Or.inr (Or.inl ⟨rfl,aa,cc,vv⟩)
  · have aa := at14 rfl
    have bb := early.1 rfl
    obtain ⟨cc,vv⟩ := fourteen a b c d aa bb late
    exact Or.inr (Or.inr (Or.inl ⟨rfl,aa,bb,cc,vv⟩))
  · obtain ⟨aa,cc⟩ := early.2.2.2.2.1 rfl
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl,aa,cc,sixteen a b c d aa cc⟩)))
  · exact (seventeen a b c d (early.2.2.2.1 rfl) late).elim
  · have aa := early.2.1 rfl
    have cc := at18 rfl
    exact Or.inr (Or.inr (Or.inr (Or.inr
      ⟨rfl,aa,cc,eighteen a b c d aa cc⟩)))

theorem source_fifteen (x a b c v : Nat)
    (p : SourceProfile x a b c v) (hv : v=15) :
    (x=13 ∧ a=1 ∧ c=0) ∨ (x=18 ∧ a=0 ∧ c=0) := by
  unfold SourceProfile at p
  omega

theorem source_ten (x a b c v : Nat)
    (p : SourceProfile x a b c v) (hv : v=10) :
    (x=12 ∧ a=0 ∧ c=1) ∨
    (x=14 ∧ a=0 ∧ b=1 ∧ c=0) ∨
    (x=16 ∧ a=1 ∧ c=1) := by
  unfold SourceProfile at p
  omega

private theorem thirteen_images : ∀ b d : Fin 2,
    sixth15 13 1 b.val=13 ∧ sixth16 13 1 b.val 0=7 ∧
    fifth17 13 1 b.val 0 d.val=15 := by decide +kernel

private theorem eighteen_images : ∀ b d : Fin 2,
    sixth15 18 0 b.val=13 ∧ sixth16 18 0 b.val 0=7 ∧
    fifth17 18 0 b.val 0 d.val=15 := by decide +kernel

theorem fifteen_images (x : Nat) (a b c d : Fin 2)
    (p : (x=13 ∧ a.val=1 ∧ c.val=0) ∨
      (x=18 ∧ a.val=0 ∧ c.val=0)) :
    c.val=0 ∧ sixth15 x a.val b.val=13 ∧
    sixth16 x a.val b.val c.val=7 ∧
    fifth17 x a.val b.val c.val d.val=15 := by
  rcases p with ⟨rfl,aa,cc⟩ | ⟨rfl,aa,cc⟩
  · rw [aa,cc]
    exact ⟨rfl,thirteen_images b d⟩
  · rw [aa,cc]
    exact ⟨rfl,eighteen_images b d⟩

#print axioms residual_projection
#print axioms source_fifteen
#print axioms source_ten
#print axioms fifteen_images
end W20ScalarT240.Terminal13HighResidual
