import P196.W20ScalarT240.Terminal13TwelveSixthAlgebra

namespace W20ScalarT240.Terminal13TwelveConditional
open Terminal13TwelveSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- An explicit conditional inlet. No theorem here asserts this late cover. -/
def FiveValues (w : Nat) : Prop :=
  w=10 ∨ w=11 ∨ w=14 ∨ w=15 ∨ w=16

/-- The bits a,b,c remain the separate phase13,14,15 cut6 carries. -/
def EarlyInverse (x a b c : Nat) : Prop :=
  (x=14 → b=1) ∧
  (x=18 → a=0) ∧
  (x=12 → c=1-a) ∧
  (x=17 → c=a) ∧
  (x=16 → a=1 ∧ c=1) ∧
  (x=13 → a=0 → c=1)

private theorem fourteen_inverse : ∀ a b c d : Fin 2,
    (14+a.val)/10=1 →
    (sixth15 14 a.val b.val+c.val)/10=1 →
    FiveValues (fifth17 14 a.val b.val c.val d.val) → b.val=1 := by
  unfold FiveValues
  decide +kernel

private theorem eighteen_inverse : ∀ a b c d : Fin 2,
    (18+a.val)/10=1 →
    (sixth15 18 a.val b.val+c.val)/10=1 →
    FiveValues (fifth17 18 a.val b.val c.val d.val) → a.val=0 := by
  unfold FiveValues
  decide +kernel

private theorem twelve_inverse : ∀ a b c d : Fin 2,
    (12+a.val)/10=1 →
    (sixth15 12 a.val b.val+c.val)/10=1 →
    FiveValues (fifth17 12 a.val b.val c.val d.val) → c.val=1-a.val := by
  unfold FiveValues
  decide +kernel

private theorem seventeen_inverse : ∀ a b c d : Fin 2,
    (17+a.val)/10=1 →
    (sixth15 17 a.val b.val+c.val)/10=1 →
    FiveValues (fifth17 17 a.val b.val c.val d.val) → c.val=a.val := by
  unfold FiveValues
  decide +kernel

private theorem sixteen_inverse : ∀ a b c d : Fin 2,
    (16+a.val)/10=1 →
    (sixth15 16 a.val b.val+c.val)/10=1 →
    FiveValues (fifth17 16 a.val b.val c.val d.val) → a.val=1 ∧ c.val=1 := by
  unfold FiveValues
  decide +kernel

private theorem thirteen_inverse : ∀ a b c d : Fin 2,
    (13+a.val)/10=1 →
    (sixth15 13 a.val b.val+c.val)/10=1 →
    FiveValues (fifth17 13 a.val b.val c.val d.val) → a.val=0 → c.val=1 := by
  unfold FiveValues
  decide +kernel

theorem conditional_early_inverse (x : Nat) (a b c d : Fin 2)
    (gate13 : (x+a.val)/10=1)
    (gate15 : (sixth15 x a.val b.val+c.val)/10=1)
    (late : FiveValues (fifth17 x a.val b.val c.val d.val)) :
    EarlyInverse x a.val b.val c.val := by
  unfold EarlyInverse
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro h
    subst x
    exact fourteen_inverse a b c d gate13 gate15 late
  · intro h
    subst x
    exact eighteen_inverse a b c d gate13 gate15 late
  · intro h
    subst x
    exact twelve_inverse a b c d gate13 gate15 late
  · intro h
    subst x
    exact seventeen_inverse a b c d gate13 gate15 late
  · intro h
    subst x
    exact sixteen_inverse a b c d gate13 gate15 late
  · intro h azero
    subst x
    exact thirteen_inverse a b c d gate13 gate15 late azero

#print axioms conditional_early_inverse
end W20ScalarT240.Terminal13TwelveConditional
