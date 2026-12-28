import P196.FoldedDFAMonitor.Actual196StateRenaming

/-!
Catalog02's enabled constraint families are total native rows and the complete
shared-prefix Catalog relation. Its adapter calls build(False) and stops at
the first nonemptiness atom. No bfs_sb, earlier-parent, parent-order or
first-letter-order constraint is included.

The finite node and word indices below are kept fixed. Only DFA state labels
move. Both directions of endpoint acceptance, every negative/implication
flag and the exact seed flag are retained. End letters are parameters, so
none and some zero are never identified.

This is a dependency-held source extension. No compiler, CNF generator or
solver was invoked to construct it. It does not enable the 171-clause helper.
-/

namespace Actual196StateRenaming.CatalogSymmetry

set_option Elab.async false

universe u v

variable {N nodes words : Nat} {S : Type u} {Z : Type v}

theorem oneHot_iff_increasing_pairs (row : Fin N → Bool) :
    ((∃ q, row q = true) ∧
      ∀ q r, q.val < r.val → row q = true → row r = false) ↔
    (∃ q, row q = true ∧ ∀ r, row r = true → r = q) := by
  constructor
  · rintro ⟨⟨q, hq⟩, hPairs⟩
    refine ⟨q, hq, ?_⟩
    intro r hr
    by_cases he : r = q
    · exact he
    · have hv : r.val ≠ q.val := by
        intro h
        exact he (Fin.ext h)
      have hOrder : r.val < q.val ∨ q.val < r.val := by omega
      rcases hOrder with hlt | hgt
      · have hz : row q = false := hPairs r q hlt hr
        rw [hq] at hz
        cases hz
      · have hz : row r = false := hPairs q r hgt hq
        rw [hr] at hz
        cases hz
  · rintro ⟨q, hq, hu⟩
    refine ⟨⟨q, hq⟩, ?_⟩
    intro a b hab ha
    cases hb : row b with
    | false => rfl
    | true =>
      have he : a = b := (hu a ha).trans (hu b hb).symm
      have hv := congrArg Fin.val he
      omega

structure CatalogAux (N nodes words : Nat) where
  path : Fin nodes → Fin N → Bool
  flag : Fin words → Bool

structure CatalogRows (D : NativeTables N S Z)
    (C : CatalogAux N nodes words) (root : Fin N) (rootNode : Fin nodes)
    (edge : Fin nodes → Fin 19 → Fin nodes → Prop)
    (nodeOf : Fin words → Fin nodes) (endOf : Fin words → Z)
    (negative : Fin words → Prop)
    (implication : Fin words → Fin words → Prop)
    (seed : Fin words) : Prop where
  oneHot : ∀ node, ∃ q, C.path node q = true ∧
    ∀ r, C.path node r = true → r = q
  rootTrace : C.path rootNode root = true
  stepTrace : ∀ node a child, edge node a child →
    ∀ q r, C.path node q = true → D.d q a r = true →
      C.path child r = true
  acceptanceIff : ∀ w q, C.path (nodeOf w) q = true →
    (C.flag w = true ↔ D.f q (endOf w) = true)
  negativeUnits : ∀ w, negative w → C.flag w = false
  implications : ∀ w v, implication w v →
    C.flag w = true → C.flag v = true
  seedUnit : C.flag seed = true

def renameCatalog (C : CatalogAux N nodes words) {root : Fin N}
    (r : Renaming root) : CatalogAux N nodes words where
  path node q := C.path node (r.backward q)
  flag w := C.flag w

theorem catalogRows_rename
    (D : NativeTables N S Z) (C : CatalogAux N nodes words)
    (root : Fin N) (rootNode : Fin nodes)
    (edge : Fin nodes → Fin 19 → Fin nodes → Prop)
    (nodeOf : Fin words → Fin nodes) (endOf : Fin words → Z)
    (negative : Fin words → Prop)
    (implication : Fin words → Fin words → Prop) (seed : Fin words)
    (r : Renaming root)
    (h : CatalogRows D C root rootNode edge nodeOf endOf negative implication seed) :
    CatalogRows (rename D r) (renameCatalog C r) root rootNode
      edge nodeOf endOf negative implication seed := by
  constructor
  · intro node
    obtain ⟨q, hq, hu⟩ := h.oneHot node
    refine ⟨r.forward q, ?_, ?_⟩
    · simpa only [renameCatalog, r.backward_forward] using hq
    · intro p hp
      have he : r.backward p = q := hu (r.backward p) hp
      calc
        p = r.forward (r.backward p) := (r.forward_backward p).symm
        _ = r.forward q := congrArg r.forward he
  · simpa only [renameCatalog, r.backward_root] using h.rootTrace
  · intro node a child he q p hq hd
    exact h.stepTrace node a child he (r.backward q) (r.backward p) hq hd
  · intro w q hq
    exact h.acceptanceIff w (r.backward q) hq
  · intro w hw
    exact h.negativeUnits w hw
  · intro w v hwv hw
    exact h.implications w v hwv hw
  · exact h.seedUnit

private theorem normalize_prefix_catalog
    (D : NativeTables N S Z) (C : CatalogAux N nodes words)
    (root : Fin N) (hroot : root.val = 0)
    (initial : S)
    (step : S → Fin 19 → S → Fin 19 → Bool → Prop)
    (finishOne : S → Z → Z → Bool → Prop)
    (finishTwo : S → Z → Fin 19 → Z → Bool → Prop)
    (rootNode : Fin nodes)
    (edge : Fin nodes → Fin 19 → Fin nodes → Prop)
    (nodeOf : Fin words → Fin nodes) (endOf : Fin words → Z)
    (negative : Fin words → Prop)
    (implication : Fin words → Fin words → Prop) (seed : Fin words)
    (hD : NativeRows D root initial step finishOne finishTwo)
    (hC : CatalogRows D C root rootNode edge nodeOf endOf negative implication seed) :
    ∀ m : Nat, m ≤ 19 →
      ∃ E : NativeTables N S Z, ∃ A : CatalogAux N nodes words,
        NativeRows E root initial step finishOne finishTwo ∧
        CatalogRows E A root rootNode edge nodeOf endOf negative implication seed ∧
        (∀ w z, Accepts E root w z ↔ Accepts D root w z) ∧
        (∀ w, A.flag w = C.flag w) ∧ RootPrefix E root m := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨D, C, hD, hC, ?_, ?_, ?_⟩
    · intro w z
      exact Iff.rfl
    · intro w
      rfl
    · intro a ha p hp
      omega
  | succ m ih =>
    intro hm
    obtain ⟨E, A, hE, hA, hLang, hFlags, hPrefix⟩ := ih (by omega)
    let a : Fin 19 := ⟨m, by omega⟩
    obtain ⟨p, hp, hu⟩ := hE.oneHot root a
    by_cases hbound : p.val ≤ m + 1
    · refine ⟨E, A, hE, hA, hLang, hFlags, ?_⟩
      intro b hb q hq
      by_cases hbOld : b.val < m
      · exact hPrefix b hbOld q hq
      · have hbSame : b = a := by
          apply Fin.ext
          change b.val = m
          omega
        subst b
        have heq : q = p := hu q hq
        rw [heq]
        exact hbound
    · have hsmall : m + 1 < N := by
        have hpN := p.isLt
        omega
      let t : Fin N := ⟨m + 1, hsmall⟩
      have htval : t.val = m + 1 := rfl
      have hp0 : p ≠ root := by
        intro he
        have hv := congrArg Fin.val he
        omega
      have ht0 : t ≠ root := by
        intro he
        have hv := congrArg Fin.val he
        omega
      let r : Renaming root := swapRenaming root p t hp0 ht0
      refine ⟨rename E r, renameCatalog A r,
        nativeRows_rename E root initial step finishOne finishTwo r hE,
        catalogRows_rename E A root rootNode edge nodeOf endOf
          negative implication seed r hA, ?_, ?_, ?_⟩
      · intro w z
        exact (accepts_rename_iff E r w z).trans (hLang w z)
      · intro w
        exact hFlags w
      · intro b hb q hq
        have hq' : E.d root b (r.backward q) = true := by
          change E.d (r.backward root) b (r.backward q) = true at hq
          simpa only [r.backward_root] using hq
        by_cases hbOld : b.val < m
        · have hl := hPrefix b hbOld (r.backward q) hq'
          have hxp : r.backward q ≠ p := by
            intro he
            have hv := congrArg Fin.val he
            omega
          have hxt : r.backward q ≠ t := by
            intro he
            have hv := congrArg Fin.val he
            omega
          have hfixed : r.forward (r.backward q) = r.backward q :=
            swapState_fixed p t (r.backward q) hxp hxt
          have hqeq : q = r.backward q :=
            (r.forward_backward q).symm.trans hfixed
          rw [hqeq]
          exact hl
        · have hbSame : b = a := by
            apply Fin.ext
            change b.val = m
            omega
          subst b
          have hback : r.backward q = p := hu (r.backward q) hq'
          have hqeq : q = t := by
            calc
              q = r.forward (r.backward q) := (r.forward_backward q).symm
              _ = r.forward p := congrArg r.forward hback
              _ = t := swapState_left p t
          rw [hqeq]
          exact Nat.le_refl (m + 1)

theorem exists_catalog_root_bounded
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
    (hD : NativeRows D root initial step finishOne finishTwo)
    (hC : CatalogRows D C root rootNode edge nodeOf endOf negative implication seed) :
    ∃ E : NativeTables N S Z, ∃ A : CatalogAux N nodes words,
      NativeRows E root initial step finishOne finishTwo ∧
      CatalogRows E A root rootNode edge nodeOf endOf negative implication seed ∧
      (∀ w z, Accepts E root w z ↔ Accepts D root w z) ∧
      (∀ w, A.flag w = C.flag w) ∧ RootBounded E root := by
  obtain ⟨E, A, hE, hA, hLang, hFlags, hPrefix⟩ :=
    normalize_prefix_catalog D C root hroot initial step finishOne finishTwo
      rootNode edge nodeOf endOf negative implication seed hD hC 19 (by omega)
  refine ⟨E, A, hE, hA, hLang, hFlags, ?_⟩
  intro a p hp
  exact hPrefix a a.isLt p hp

theorem catalog_native_equivalence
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
      RootBounded E root) := by
  constructor
  · rintro ⟨D, C, hD, hC⟩
    obtain ⟨E, A, hE, hA, _, _, hBound⟩ :=
      exists_catalog_root_bounded D C root hroot initial step finishOne finishTwo
        rootNode edge nodeOf endOf negative implication seed hD hC
    exact ⟨E, A, hE, hA, hBound⟩
  · rintro ⟨E, A, hE, hA, _⟩
    exact ⟨E, A, hE, hA⟩

theorem catalog_closed_safe_seed_normalization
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
      (∀ w, A.flag w = C.flag w) ∧ RootBounded E root := by
  obtain ⟨E, A, hE, hA, hLang, hFlags, hBound⟩ :=
    exists_catalog_root_bounded D C root hroot initial step finishOne finishTwo
      rootNode edge nodeOf endOf negative implication seed hD hC
  refine ⟨E, A, hE, hA, ?_, ?_, (hLang seedWord seedEnd).mpr hSeed,
    hLang, hFlags, hBound⟩
  · exact (languageClosed_congr D E root valid next hLang).mpr hClosed
  · exact (languageSafe_congr D E root valid bad hLang).mpr hSafe

end Actual196StateRenaming.CatalogSymmetry

#print axioms Actual196StateRenaming.CatalogSymmetry.oneHot_iff_increasing_pairs
#print axioms Actual196StateRenaming.CatalogSymmetry.catalogRows_rename
#print axioms Actual196StateRenaming.CatalogSymmetry.exists_catalog_root_bounded
#print axioms Actual196StateRenaming.CatalogSymmetry.catalog_native_equivalence
#print axioms Actual196StateRenaming.CatalogSymmetry.catalog_closed_safe_seed_normalization

#eval IO.println "D64B_ACTUAL196_CATALOG_ROOT_SYMMETRY01_COMPLETE"
