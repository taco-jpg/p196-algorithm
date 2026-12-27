import Std

/-!
State-label symmetry for the complete total native DFA clauses.

The transducer predicates and end alphabet are parameters. Only DFA-state
labels move: no letter, endpoint, transducer state, validity condition, or
seed word changes. Unreachable DFA states are permitted throughout.

This is a new source-only lemma. It does not construct a certificate for 196,
run a solver, or replace the existing finite checker or its soundness bridge.
-/

namespace Actual196StateRenaming

set_option Elab.async false

universe u v

structure NativeTables (N : Nat) (S : Type u) (Z : Type v) where
  d : Fin N → Fin 19 → Fin N → Bool
  f : Fin N → Z → Bool
  rc : Fin N → Fin N → S → Bool
  x : Fin N → Fin N → S → Fin 19 → Bool
  rs : Fin N → S → Bool → Bool

variable {N : Nat} {S : Type u} {Z : Type v}

/-- The native total one-hot, closure, and safety clauses before the old
nonemptiness block. The same fixed transducer predicates occur on both sides
of every subsequent renaming theorem. -/
structure NativeRows (D : NativeTables N S Z) (root : Fin N)
    (initial : S)
    (step : S → Fin 19 → S → Fin 19 → Bool → Prop)
    (finishOne : S → Z → Z → Bool → Prop)
    (finishTwo : S → Z → Fin 19 → Z → Bool → Prop) : Prop where
  oneHot : ∀ q a, ∃ p, D.d q a p = true ∧
    ∀ r, D.d q a r = true → r = p
  closureStart : D.rc root root initial = true
  closureFactor : ∀ s a, (∃ t o e, step s a t o e) →
    ∀ q r p, D.rc q r s = true → D.d q a p = true →
      D.x p r s a = true
  closureStep : ∀ s a t o e, step s a t o e →
    ∀ p r q, D.x p r s a = true → D.d r o q = true →
      D.rc p q t = true
  closureOne : ∀ s z out e, finishOne s z out e →
    ∀ q r, D.rc q r s = true → D.f q z = true →
      D.f r out = true
  closureTwo : ∀ s z a out e, finishTwo s z a out e →
    ∀ q r p, D.rc q r s = true → D.f q z = true →
      D.d r a p = true → D.f p out = true
  safetyStart : D.rs root initial true = true
  safetyStep : ∀ s a t o e, step s a t o e →
    ∀ pal q p, D.rs q s pal = true → D.d q a p = true →
      D.rs p t (pal && e) = true
  safetyOne : ∀ s z out, finishOne s z out true →
    ∀ q, D.rs q s true = true → D.f q z = false
  safetyTwo : ∀ s z a out, finishTwo s z a out true →
    ∀ q, D.rs q s true = true → D.f q z = false

structure Renaming (root : Fin N) where
  forward : Fin N → Fin N
  backward : Fin N → Fin N
  backward_forward : ∀ q, backward (forward q) = q
  forward_backward : ∀ q, forward (backward q) = q
  forward_root : forward root = root

theorem Renaming.backward_root {root : Fin N} (r : Renaming root) :
    r.backward root = root := by
  have h := r.backward_forward root
  rw [r.forward_root] at h
  exact h

def rename (D : NativeTables N S Z) {root : Fin N}
    (r : Renaming root) : NativeTables N S Z where
  d q a p := D.d (r.backward q) a (r.backward p)
  f q z := D.f (r.backward q) z
  rc q p s := D.rc (r.backward q) (r.backward p) s
  x p q s a := D.x (r.backward p) (r.backward q) s a
  rs q s pal := D.rs (r.backward q) s pal

theorem nativeRows_rename
    (D : NativeTables N S Z) (root : Fin N) (initial : S)
    (step : S → Fin 19 → S → Fin 19 → Bool → Prop)
    (finishOne : S → Z → Z → Bool → Prop)
    (finishTwo : S → Z → Fin 19 → Z → Bool → Prop)
    (r : Renaming root)
    (h : NativeRows D root initial step finishOne finishTwo) :
    NativeRows (rename D r) root initial step finishOne finishTwo := by
  constructor
  · intro q a
    obtain ⟨p, hp, hu⟩ := h.oneHot (r.backward q) a
    refine ⟨r.forward p, ?_, ?_⟩
    · simpa only [rename, r.backward_forward] using hp
    · intro c hc
      have he : r.backward c = p := hu (r.backward c) hc
      calc
        c = r.forward (r.backward c) := (r.forward_backward c).symm
        _ = r.forward p := congrArg r.forward he
  · simpa only [rename, r.backward_root] using h.closureStart
  · intro s a hs q r' p hrc hd
    exact h.closureFactor s a hs (r.backward q) (r.backward r')
      (r.backward p) hrc hd
  · intro s a t o e hs p r' q hx hd
    exact h.closureStep s a t o e hs (r.backward p) (r.backward r')
      (r.backward q) hx hd
  · intro s z out e hs q r' hrc hf
    exact h.closureOne s z out e hs (r.backward q) (r.backward r') hrc hf
  · intro s z a out e hs q r' p hrc hf hd
    exact h.closureTwo s z a out e hs (r.backward q) (r.backward r')
      (r.backward p) hrc hf hd
  · simpa only [rename, r.backward_root] using h.safetyStart
  · intro s a t o e hs pal q p hr hd
    exact h.safetyStep s a t o e hs pal (r.backward q) (r.backward p) hr hd
  · intro s z out hs q hr
    exact h.safetyOne s z out hs (r.backward q) hr
  · intro s z a out hs q hr
    exact h.safetyTwo s z a out hs (r.backward q) hr

def Run (D : NativeTables N S Z) : List (Fin 19) → Fin N → Fin N → Prop
  | [], q, p => q = p
  | a :: w, q, p => ∃ t, D.d q a t = true ∧ Run D w t p

def Accepts (D : NativeTables N S Z) (root : Fin N)
    (w : List (Fin 19)) (z : Z) : Prop :=
  ∃ p, Run D w root p ∧ D.f p z = true

def Reachable (D : NativeTables N S Z) (root q : Fin N) : Prop :=
  ∃ w, Run D w root q

theorem run_rename_iff (D : NativeTables N S Z) {root : Fin N}
    (r : Renaming root) (w : List (Fin 19)) (q p : Fin N) :
    Run (rename D r) w q p ↔ Run D w (r.backward q) (r.backward p) := by
  induction w generalizing q p with
  | nil =>
    change q = p ↔ r.backward q = r.backward p
    constructor
    · exact congrArg r.backward
    · intro h
      calc
        q = r.forward (r.backward q) := (r.forward_backward q).symm
        _ = r.forward (r.backward p) := congrArg r.forward h
        _ = p := r.forward_backward p
  | cons a w ih =>
    change (∃ t, (rename D r).d q a t = true ∧
      Run (rename D r) w t p) ↔
      ∃ t, D.d (r.backward q) a t = true ∧ Run D w t (r.backward p)
    constructor
    · rintro ⟨t, hd, ht⟩
      exact ⟨r.backward t, hd, (ih t p).mp ht⟩
    · rintro ⟨t, hd, ht⟩
      refine ⟨r.forward t, ?_, (ih (r.forward t) p).mpr ?_⟩
      · simpa only [rename, r.backward_forward] using hd
      · simpa only [r.backward_forward] using ht

theorem accepts_rename_iff (D : NativeTables N S Z) {root : Fin N}
    (r : Renaming root) (w : List (Fin 19)) (z : Z) :
    Accepts (rename D r) root w z ↔ Accepts D root w z := by
  constructor
  · rintro ⟨p, hp, hf⟩
    refine ⟨r.backward p, ?_, hf⟩
    simpa only [r.backward_root] using (run_rename_iff D r w root p).mp hp
  · rintro ⟨p, hp, hf⟩
    refine ⟨r.forward p, (run_rename_iff D r w root (r.forward p)).mpr ?_, ?_⟩
    · simpa only [r.backward_root, r.backward_forward] using hp
    · simpa only [rename, r.backward_forward] using hf

theorem reachable_rename_iff (D : NativeTables N S Z) {root : Fin N}
    (r : Renaming root) (q : Fin N) :
    Reachable (rename D r) root q ↔ Reachable D root (r.backward q) := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨w, ?_⟩
    simpa only [r.backward_root] using (run_rename_iff D r w root q).mp hw
  · rintro ⟨w, hw⟩
    refine ⟨w, (run_rename_iff D r w root q).mpr ?_⟩
    simpa only [r.backward_root] using hw

/-- Complete semantic closure, with arbitrary unchanged valid-word and
successor relations. Neither relation is approximated by a prefix. -/
def LanguageClosed (D : NativeTables N S Z) (root : Fin N)
    (valid : List (Fin 19) → Z → Prop)
    (next : List (Fin 19) → Z → List (Fin 19) → Z → Prop) : Prop :=
  ∀ w z v t, valid w z → next w z v t →
    Accepts D root w z → Accepts D root v t

def LanguageSafe (D : NativeTables N S Z) (root : Fin N)
    (valid bad : List (Fin 19) → Z → Prop) : Prop :=
  ∀ w z, valid w z → Accepts D root w z → ¬ bad w z

theorem languageClosed_congr (D E : NativeTables N S Z) (root : Fin N)
    (valid : List (Fin 19) → Z → Prop)
    (next : List (Fin 19) → Z → List (Fin 19) → Z → Prop)
    (h : ∀ w z, Accepts E root w z ↔ Accepts D root w z) :
    LanguageClosed E root valid next ↔ LanguageClosed D root valid next := by
  constructor
  · intro he w z v t hv hn hw
    exact (h v t).mp (he w z v t hv hn ((h w z).mpr hw))
  · intro hd w z v t hv hn hw
    exact (h v t).mpr (hd w z v t hv hn ((h w z).mp hw))

theorem languageSafe_congr (D E : NativeTables N S Z) (root : Fin N)
    (valid bad : List (Fin 19) → Z → Prop)
    (h : ∀ w z, Accepts E root w z ↔ Accepts D root w z) :
    LanguageSafe E root valid bad ↔ LanguageSafe D root valid bad := by
  constructor
  · intro he w z hv hw
    exact he w z hv ((h w z).mpr hw)
  · intro hd w z hv hw
    exact hd w z hv ((h w z).mp hw)

def swapState (x y q : Fin N) : Fin N :=
  if q = x then y else if q = y then x else q

theorem swapState_left (x y : Fin N) : swapState x y x = y := by
  simp only [swapState, if_pos rfl]

theorem swapState_right (x y : Fin N) : swapState x y y = x := by
  by_cases h : y = x
  · subst y
    exact swapState_left x x
  · simp only [swapState, if_neg h, if_pos rfl]

theorem swapState_fixed (x y q : Fin N) (hx : q ≠ x) (hy : q ≠ y) :
    swapState x y q = q := by
  simp only [swapState, if_neg hx, if_neg hy]

theorem swapState_involutive (x y q : Fin N) :
    swapState x y (swapState x y q) = q := by
  by_cases hx : q = x
  · subst q
    rw [swapState_left, swapState_right]
  · by_cases hy : q = y
    · subst q
      rw [swapState_right, swapState_left]
    · have h := swapState_fixed x y q hx hy
      simpa only [h]

def swapRenaming (root x y : Fin N) (hx : x ≠ root) (hy : y ≠ root) :
    Renaming root where
  forward := swapState x y
  backward := swapState x y
  backward_forward := swapState_involutive x y
  forward_backward := swapState_involutive x y
  forward_root := swapState_fixed x y root (Ne.symm hx) (Ne.symm hy)

def RootPrefix (D : NativeTables N S Z) (root : Fin N) (m : Nat) : Prop :=
  ∀ a : Fin 19, a.val < m → ∀ p : Fin N,
    D.d root a p = true → p.val ≤ a.val + 1

def RootBounded (D : NativeTables N S Z) (root : Fin N) : Prop :=
  ∀ a : Fin 19, ∀ p : Fin N, D.d root a p = true → p.val ≤ a.val + 1

/-- Label only the start-row destinations. At stage m, a swap cannot alter
a previously constrained destination: its label is at most m, while both
swapped labels are greater than m. No reachability hypothesis is used. -/
theorem normalize_prefix
    (D : NativeTables N S Z) (root : Fin N) (hroot : root.val = 0)
    (initial : S)
    (step : S → Fin 19 → S → Fin 19 → Bool → Prop)
    (finishOne : S → Z → Z → Bool → Prop)
    (finishTwo : S → Z → Fin 19 → Z → Bool → Prop)
    (hD : NativeRows D root initial step finishOne finishTwo) :
    ∀ m : Nat, m ≤ 19 →
      ∃ E : NativeTables N S Z,
        NativeRows E root initial step finishOne finishTwo ∧
        (∀ w z, Accepts E root w z ↔ Accepts D root w z) ∧
        RootPrefix E root m := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨D, hD, ?_, ?_⟩
    · intro w z
      exact Iff.rfl
    · intro a ha p hp
      omega
  | succ m ih =>
    intro hm
    obtain ⟨E, hE, hLang, hPrefix⟩ := ih (by omega)
    let a : Fin 19 := ⟨m, by omega⟩
    obtain ⟨p, hp, hu⟩ := hE.oneHot root a
    by_cases hbound : p.val ≤ m + 1
    · refine ⟨E, hE, hLang, ?_⟩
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
      refine ⟨rename E r,
        nativeRows_rename E root initial step finishOne finishTwo r hE, ?_, ?_⟩
      · intro w z
        exact (accepts_rename_iff E r w z).trans (hLang w z)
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

/-- Every total native model has an equivalent start-row-bounded model with
the same number of states, the same full word language, and all native
closure/safety witnesses. -/
theorem exists_root_bounded
    (D : NativeTables N S Z) (root : Fin N) (hroot : root.val = 0)
    (initial : S)
    (step : S → Fin 19 → S → Fin 19 → Bool → Prop)
    (finishOne : S → Z → Z → Bool → Prop)
    (finishTwo : S → Z → Fin 19 → Z → Bool → Prop)
    (hD : NativeRows D root initial step finishOne finishTwo) :
    ∃ E : NativeTables N S Z,
      NativeRows E root initial step finishOne finishTwo ∧
      (∀ w z, Accepts E root w z ↔ Accepts D root w z) ∧
      RootBounded E root := by
  obtain ⟨E, hE, hLang, hPrefix⟩ :=
    normalize_prefix D root hroot initial step finishOne finishTwo hD 19 (by omega)
  refine ⟨E, hE, hLang, ?_⟩
  intro a p hp
  exact hPrefix a a.isLt p hp

/-- Add any one exact seed word and the full semantic Closed/Safe premises.
The bounded-label search is equivalent at the same state count. -/
theorem seeded_closed_safe_equivalence
    (root : Fin N) (hroot : root.val = 0) (initial : S)
    (step : S → Fin 19 → S → Fin 19 → Bool → Prop)
    (finishOne : S → Z → Z → Bool → Prop)
    (finishTwo : S → Z → Fin 19 → Z → Bool → Prop)
    (valid bad : List (Fin 19) → Z → Prop)
    (next : List (Fin 19) → Z → List (Fin 19) → Z → Prop)
    (seed : List (Fin 19)) (center : Z) :
    (∃ D : NativeTables N S Z,
      NativeRows D root initial step finishOne finishTwo ∧
      LanguageClosed D root valid next ∧ LanguageSafe D root valid bad ∧
      Accepts D root seed center) ↔
    (∃ E : NativeTables N S Z,
      NativeRows E root initial step finishOne finishTwo ∧
      LanguageClosed E root valid next ∧ LanguageSafe E root valid bad ∧
      Accepts E root seed center ∧ RootBounded E root) := by
  constructor
  · rintro ⟨D, hD, hClosed, hSafe, hSeed⟩
    obtain ⟨E, hE, hLang, hBound⟩ :=
      exists_root_bounded D root hroot initial step finishOne finishTwo hD
    refine ⟨E, hE, ?_, ?_, (hLang seed center).mpr hSeed, hBound⟩
    · exact (languageClosed_congr D E root valid next hLang).mpr hClosed
    · exact (languageSafe_congr D E root valid bad hLang).mpr hSafe
  · rintro ⟨E, hE, hClosed, hSafe, hSeed, _⟩
    exact ⟨E, hE, hClosed, hSafe, hSeed⟩

theorem seeded_native_equivalence
    (root : Fin N) (hroot : root.val = 0) (initial : S)
    (step : S → Fin 19 → S → Fin 19 → Bool → Prop)
    (finishOne : S → Z → Z → Bool → Prop)
    (finishTwo : S → Z → Fin 19 → Z → Bool → Prop)
    (seed : List (Fin 19)) (center : Z) :
    (∃ D : NativeTables N S Z,
      NativeRows D root initial step finishOne finishTwo ∧
      Accepts D root seed center) ↔
    (∃ E : NativeTables N S Z,
      NativeRows E root initial step finishOne finishTwo ∧
      Accepts E root seed center ∧ RootBounded E root) := by
  constructor
  · rintro ⟨D, hD, hSeed⟩
    obtain ⟨E, hE, hLang, hBound⟩ :=
      exists_root_bounded D root hroot initial step finishOne finishTwo hD
    exact ⟨E, hE, (hLang seed center).mpr hSeed, hBound⟩
  · rintro ⟨E, hE, hSeed, _⟩
    exact ⟨E, hE, hSeed⟩

/-- Every fixed negative-word or implication Catalog condition is retained
because the complete acceptance predicates, not only the seed, are equal. -/
theorem acceptance_predicate_eq (D E : NativeTables N S Z) (root : Fin N)
    (h : ∀ w z, Accepts E root w z ↔ Accepts D root w z) :
    Accepts E root = Accepts D root := by
  funext w z
  exact propext (h w z)

/-- Any fixed condition on the complete accepted language, including the
exact seed and every Catalog negative/implication, survives normalization.
A condition on state names is intentionally not admitted by this interface. -/
theorem native_language_property_equivalence
    (root : Fin N) (hroot : root.val = 0) (initial : S)
    (step : S → Fin 19 → S → Fin 19 → Bool → Prop)
    (finishOne : S → Z → Z → Bool → Prop)
    (finishTwo : S → Z → Fin 19 → Z → Bool → Prop)
    (property : (List (Fin 19) → Z → Prop) → Prop) :
    (∃ D : NativeTables N S Z,
      NativeRows D root initial step finishOne finishTwo ∧
      property (Accepts D root)) ↔
    (∃ E : NativeTables N S Z,
      NativeRows E root initial step finishOne finishTwo ∧
      property (Accepts E root) ∧ RootBounded E root) := by
  constructor
  · rintro ⟨D, hD, hProperty⟩
    obtain ⟨E, hE, hLang, hBound⟩ :=
      exists_root_bounded D root hroot initial step finishOne finishTwo hD
    refine ⟨E, hE, ?_, hBound⟩
    rw [acceptance_predicate_eq D E root hLang]
    exact hProperty
  · rintro ⟨E, hE, hProperty, _⟩
    exact ⟨E, hE, hProperty⟩

theorem run_snoc (D : NativeTables N S Z) (w : List (Fin 19))
    (q p r : Fin N) (a : Fin 19)
    (hw : Run D w q p) (hd : D.d p a r = true) :
    Run D (w ++ [a]) q r := by
  induction w generalizing q with
  | nil =>
    change q = p at hw
    subst q
    exact ⟨r, hd, rfl⟩
  | cons b w ih =>
    obtain ⟨t, ht, hrest⟩ := hw
    exact ⟨t, ht, ih t hrest⟩

/-- The earlier-parent requirement present in vendor bfs_sb forces every
state to be reachable. This requirement is absent from RootBounded. -/
theorem earlierParents_reachable (D : NativeTables N S Z) (root : Fin N)
    (hParent : ∀ q : Fin N, q ≠ root →
      ∃ p : Fin N, ∃ a : Fin 19, p.val < q.val ∧ D.d p a q = true) :
    ∀ q : Fin N, Reachable D root q := by
  have below : ∀ n : Nat, ∀ q : Fin N, q.val < n → Reachable D root q := by
    intro n
    induction n with
    | zero =>
      intro q hq
      omega
    | succ n ih =>
      intro q hq
      by_cases hOld : q.val < n
      · exact ih q hOld
      · by_cases hRoot : q = root
        · subst q
          exact ⟨[], rfl⟩
        · obtain ⟨p, a, hpq, hd⟩ := hParent q hRoot
          have hp : p.val < n := by omega
          obtain ⟨w, hw⟩ := ih p hp
          exact ⟨w ++ [a], run_snoc D w root p q a hw hd⟩
  intro q
  exact below N q q.isLt

/-- Number of forbidden start-row targets at a fixed state count. -/
def rootBoundClauseCount (states : Nat) : Nat :=
  (List.range 19).foldl (fun total a => total + (states - (a + 2))) 0

theorem rootBoundClauseCount_twenty : rootBoundClauseCount 20 = 171 := by
  decide

end Actual196StateRenaming

#print axioms Actual196StateRenaming.nativeRows_rename
#print axioms Actual196StateRenaming.accepts_rename_iff
#print axioms Actual196StateRenaming.reachable_rename_iff
#print axioms Actual196StateRenaming.exists_root_bounded
#print axioms Actual196StateRenaming.seeded_native_equivalence
#print axioms Actual196StateRenaming.seeded_closed_safe_equivalence
#print axioms Actual196StateRenaming.earlierParents_reachable
#print axioms Actual196StateRenaming.native_language_property_equivalence

#print axioms Actual196StateRenaming.rootBoundClauseCount_twenty

#eval IO.println "D64B_ACTUAL196_STATE_RENAMING_ROOT_BOUNDS01_COMPLETE"
