import P196.FoldedDFAMonitor.Actual196CatalogRootSymmetry

/-!
Exact Boolean semantics for the inert root-row helper's forbidden units.
At twenty states, Fin bounds supply target<20 and a.val+2≤target is exactly
membership in the helper's range(letter+2,20). RootUnits requires the
existing d atom to be false; it introduces no variable or reachability cut.

The complete native/Catalog model and fixed Closed/Safe/seed premises are
retained. This file does not edit or invoke the encoder or root-row helper.
Parent kernel acceptance and a separately reviewed integration are required.
-/

namespace Actual196StateRenaming.CatalogSymmetry.RootClauses

set_option Elab.async false

universe u v

variable {N nodes words : Nat} {S : Type u} {Z : Type v}

def RootUnits (D : NativeTables N S Z) (root : Fin N) : Prop :=
  ∀ a : Fin 19, ∀ p : Fin N, a.val + 2 ≤ p.val → D.d root a p = false

theorem rootUnits_iff_rootBounded (D : NativeTables N S Z) (root : Fin N) :
    RootUnits D root ↔ RootBounded D root := by
  constructor
  · intro h a p hp
    by_cases hle : p.val ≤ a.val + 1
    · exact hle
    · have hlow : a.val + 2 ≤ p.val := by omega
      have hf : D.d root a p = false := h a p hlow
      rw [hp] at hf
      cases hf
  · intro h a p hp
    cases he : D.d root a p with
    | false => rfl
    | true =>
      have hb : p.val ≤ a.val + 1 := h a p he
      omega

theorem catalog_units_equivalence
    (root : Fin N) (hroot : root.val = 0) (initial : S)
    (step : S → Fin 19 → S → Fin 19 → Bool → Prop)
    (finishOne : S → Z → Z → Bool → Prop)
    (finishTwo : S → Z → Fin 19 → Z → Bool → Prop)
    (rootNode : Fin nodes)
    (edge : Fin nodes → Fin 19 → Fin nodes → Prop)
    (nodeOf : Fin words → Fin nodes) (endOf : Fin words → Z)
    (negative : Fin words → Prop)
    (implication : Fin words → Fin words → Prop) (seed : Fin words) :
    (∃ D : NativeTables N S Z, ∃ C : CatalogAux N nodes words,
      NativeRows D root initial step finishOne finishTwo ∧
      CatalogRows D C root rootNode edge nodeOf endOf negative implication seed) ↔
    (∃ E : NativeTables N S Z, ∃ A : CatalogAux N nodes words,
      NativeRows E root initial step finishOne finishTwo ∧
      CatalogRows E A root rootNode edge nodeOf endOf negative implication seed ∧
      RootUnits E root) := by
  constructor
  · intro h
    obtain ⟨E, A, hE, hA, hBound⟩ :=
      (catalog_native_equivalence root hroot initial step finishOne finishTwo
        rootNode edge nodeOf endOf negative implication seed).mp h
    exact ⟨E, A, hE, hA, (rootUnits_iff_rootBounded E root).mpr hBound⟩
  · rintro ⟨E, A, hE, hA, _⟩
    exact ⟨E, A, hE, hA⟩

theorem catalog_closed_safe_seed_units
    (D : NativeTables N S Z) (C : CatalogAux N nodes words)
    (root : Fin N) (hroot : root.val = 0) (initial : S)
    (step : S → Fin 19 → S → Fin 19 → Bool → Prop)
    (finishOne : S → Z → Z → Bool → Prop)
    (finishTwo : S → Z → Fin 19 → Z → Bool → Prop)
    (rootNode : Fin nodes)
    (edge : Fin nodes → Fin 19 → Fin nodes → Prop)
    (nodeOf : Fin words → Fin nodes) (endOf : Fin words → Z)
    (negative : Fin words → Prop)
    (implication : Fin words → Fin words → Prop) (seed : Fin words)
    (valid bad : List (Fin 19) → Z → Prop)
    (next : List (Fin 19) → Z → List (Fin 19) → Z → Prop)
    (seedWord : List (Fin 19)) (seedEnd : Z)
    (hD : NativeRows D root initial step finishOne finishTwo)
    (hC : CatalogRows D C root rootNode edge nodeOf endOf negative implication seed)
    (hClosed : LanguageClosed D root valid next)
    (hSafe : LanguageSafe D root valid bad)
    (hSeed : Accepts D root seedWord seedEnd) :
    ∃ E : NativeTables N S Z, ∃ A : CatalogAux N nodes words,
      NativeRows E root initial step finishOne finishTwo ∧
      CatalogRows E A root rootNode edge nodeOf endOf negative implication seed ∧
      LanguageClosed E root valid next ∧ LanguageSafe E root valid bad ∧
      Accepts E root seedWord seedEnd ∧
      (∀ w z, Accepts E root w z ↔ Accepts D root w z) ∧
      (∀ w, A.flag w = C.flag w) ∧ RootUnits E root := by
  obtain ⟨E, A, hE, hA, hClosedE, hSafeE, hSeedE, hLang, hFlags, hBound⟩ :=
    catalog_closed_safe_seed_normalization D C root hroot initial step
      finishOne finishTwo rootNode edge nodeOf endOf negative implication seed
      valid bad next seedWord seedEnd hD hC hClosed hSafe hSeed
  exact ⟨E, A, hE, hA, hClosedE, hSafeE, hSeedE, hLang, hFlags,
    (rootUnits_iff_rootBounded E root).mpr hBound⟩

end Actual196StateRenaming.CatalogSymmetry.RootClauses

#print axioms Actual196StateRenaming.CatalogSymmetry.RootClauses.rootUnits_iff_rootBounded
#print axioms Actual196StateRenaming.CatalogSymmetry.RootClauses.catalog_units_equivalence
#print axioms Actual196StateRenaming.CatalogSymmetry.RootClauses.catalog_closed_safe_seed_units
#eval IO.println "D64B_ACTUAL196_CATALOG_ROOT_UNIT_SEMANTICS01_COMPLETE"
