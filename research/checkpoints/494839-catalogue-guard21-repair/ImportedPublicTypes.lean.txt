import P196.CarrySwitchMaximalCatalogue

open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchCofinalMaximal

set_option autoImplicit false
set_option Elab.async false
universe u

example {d : Nat}
    (R : Nat → Nat → Prop) (x : Nat → Fin d → Nat)
    (hDown : Downward R) :
    ∃ profiles : List (Fin d → Option Nat),
      ∀ q, MaximalProfile R x q → q ∈ profiles := by
  exact N152CarrySeparation.CarrySwitchMaximalCatalogue.all_maximal_profiles_finite R x hDown

example {ι : Type u}
    (controls : List ι) (d : ι → Nat)
    (R : ι → Nat → Nat → Prop)
    (x : (a : ι) → Nat → Fin (d a) → Nat)
    (hDown : ∀ a, Downward (R a)) :
    ∃ profiles : List (Sigma (fun a : ι => Fin (d a) → Option Nat)),
      ∀ a, a ∈ controls → ∀ p,
        MaximalProfile (R a) (x a) p →
          Sigma.mk a p ∈ profiles := by
  exact N152CarrySeparation.CarrySwitchMaximalCatalogue.maximal_profile_family_finite controls d R x hDown

example {ι : Type u}
    (controls : List ι) (d : ι → Nat)
    (R : ι → Nat → Nat → Prop)
    (x : (a : ι) → Nat → Fin (d a) → Nat)
    (hDown : ∀ a, Downward (R a)) :
    ∃ profiles : List (Sigma (fun a : ι => Fin (d a) → Option Nat)),
      ∀ c, c ∈ profiles ↔
        c.1 ∈ controls ∧ MaximalProfile (R c.1) (x c.1) c.2 := by
  exact N152CarrySeparation.CarrySwitchMaximalCatalogue.exact_maximal_profile_catalogue controls d R x hDown

#print axioms N152CarrySeparation.CarrySwitchMaximalCatalogue.all_maximal_profiles_finite
#print axioms N152CarrySeparation.CarrySwitchMaximalCatalogue.maximal_profile_family_finite
#print axioms N152CarrySeparation.CarrySwitchMaximalCatalogue.exact_maximal_profile_catalogue
