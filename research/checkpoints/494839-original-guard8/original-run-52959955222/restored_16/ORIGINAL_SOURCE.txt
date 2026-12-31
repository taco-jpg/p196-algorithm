import P196.OriginalArithmeticGuard.GuardedDFA
import P196.OriginalArithmeticGuard.NearFullEntry

/-! Two-step provenance refinement for the original DFA problem.
The finite forward-image construction is an explicit remaining input.
No universal entry into the excluded terminal shape is asserted. -/
namespace P196.OriginalArithmeticGuard.TwoStepRefinement

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.NearFullEntry

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

def seedWord : Word := ⟨[7], some 18⟩

private theorem seed_ready : Ready seedWord := by decide

private theorem seed_step :
    stepWord seedWord = (⟨[15], some 16⟩ : Word) := by decide

theorem ready_step {w : Word} (hr : Ready w) : Ready (stepWord w) := by
  exact ready_foldPrefix
    (NormalizationBridge.admissible_next (columns w) (width w)
      (ready_admissible hr))

def H2 {N : Nat} (M : DFA N) (v : Word) : Prop :=
  v = seedWord ∨ v = stepWord seedWord ∨
    ∃ w : Word, Ready w ∧ M.accepts w ∧ G w ∧
      v = stepWord (stepWord w)

/-- A literal folded-word shape; both endpoint pairs are unrestricted. -/
def NearFull18 (v : Word) : Prop :=
  ∃ m : Nat, 3 ≤ m ∧ v.center = none ∧ v.pairs.length = m ∧
    ∀ i : Nat, 1 ≤ i → i < m - 1 → v.pairs[i]? = some 18

theorem nearFull18_foldPrefix_elim (L : Nat) (q : Nat → Nat)
    (h : NearFull18 (foldPrefix L q)) :
    ∃ m : Nat, 3 ≤ m ∧ L = 2 * m ∧
      ∀ i : Nat, 1 ≤ i → i < m - 1 → q i = 18 := by
  rcases h with ⟨m, hm, hc, hl, hr⟩
  have hhalf : L / 2 = m := by
    simpa only [foldPrefix, List.length_ofFn] using hl
  have heven : L % 2 = 0 := by
    by_cases he : L % 2 = 0
    · exact he
    · have hbad : (some (q (L / 2)) : Option Nat) = none := by
        simpa only [foldPrefix, inputCenter, if_neg he] using hc
      cases hbad
  refine ⟨m, hm, by omega, ?_⟩
  intro i hi1 hi
  have hi' : i < L / 2 := by omega
  have hget := hr i hi1 hi
  have heq : some (q i) = some 18 := by
    simpa only [foldPrefix, List.getElem?_ofFn, dif_pos hi'] using hget
  exact Option.some.inj heq

theorem H2_ready {N : Nat} (M : DFA N) (v : Word) (h : H2 M v) :
    Ready v := by
  rcases h with h | h | ⟨w, hr, _, _, h⟩
  · rw [h]
    exact seed_ready
  · rw [h]
    exact ready_step seed_ready
  · rw [h]
    exact ready_step (ready_step hr)

theorem H2_guarded {N : Nat} (M : DFA N) (v : Word) (h : H2 M v) :
    G v := by
  rcases h with h | h | ⟨w, hr, _, hg, h⟩
  · rw [h]
    exact G_seed
  · rw [h]
    exact G_stepWord seedWord seed_ready G_seed
  · rw [h]
    exact G_stepWord (stepWord w) (ready_step hr) (G_stepWord w hr hg)

theorem H2_subset {N : Nat} (M : DFA N) (hc : Closed M)
    (hs : M.accepts seedWord) (v : Word) (h : H2 M v) :
    M.accepts v := by
  rcases h with h | h | ⟨w, hr, ha, _, h⟩
  · rw [h]
    exact hs
  · rw [h]
    exact ready_step_accepted M hc seed_ready hs
  · rw [h]
    exact ready_step_accepted M hc (ready_step hr)
      (ready_step_accepted M hc hr ha)

theorem H2_step {N : Nat} (M : DFA N) (hc : Closed M)
    (hs : M.accepts seedWord) (v : Word) (h : H2 M v) :
    H2 M (stepWord v) := by
  rcases h with h | h | ⟨w, hr, ha, hg, h⟩
  · exact Or.inr (Or.inl (congrArg stepWord h))
  · refine Or.inr (Or.inr ⟨seedWord, seed_ready, hs, G_seed, ?_⟩)
    exact congrArg stepWord h
  · refine Or.inr (Or.inr
      ⟨stepWord w, ready_step hr, ready_step_accepted M hc hr ha,
        G_stepWord w hr hg, ?_⟩)
    exact congrArg stepWord h

theorem H2_not_nearFull18 {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (v : Word) (hv : H2 M v) :
    ¬ NearFull18 v := by
  intro hn
  rcases hv with h | h | ⟨w, hr, ha, hg, h⟩
  · rw [h] at hn
    obtain ⟨m, hm, hcenter, _, _⟩ := hn
    exact (by decide : seedWord.center ≠ none) hcenter
  · rw [h] at hn
    obtain ⟨m, hm, hcenter, _, _⟩ := hn
    exact (by decide : (stepWord seedWord).center ≠ none) hcenter
  · have had := ready_admissible hr
    have heq : stepWord (stepWord w) =
        foldPrefix (nextWidth (nextColumns (columns w) (width w))
          (nextWidth (columns w) (width w)))
          (nextColumns (nextColumns (columns w) (width w))
            (nextWidth (columns w) (width w))) := by
      exact stepWord_foldPrefix
        (NormalizationBridge.admissible_next (columns w) (width w) had)
    rw [h, heq] at hn
    obtain ⟨m, hm, hwidth, hrun⟩ :=
      nearFull18_foldPrefix_elim _ _ hn
    apply closed_safe_guarded_two_step_nearfull_impossible
      M hc hs (columns w) (width w) m had
      (by rwa [ready_fold hr]) (by rwa [ready_fold hr]) hm hwidth hrun

/-- Exact forward-image regularity is the remaining finite construction.
The witness must be Ready, and the image is the original stepWord. -/
def ExactForwardImages : Prop :=
  ∀ (N : Nat) (A : DFA N), ∃ K : Nat, ∃ B : DFA K,
    ∀ v : Word, B.accepts v ↔
      ∃ w : Word, Ready w ∧ A.accepts w ∧ v = stepWord w

/-- Conditional only on exact finite forward-image recognition.  The result
is an original Closed/Safe seed-accepting DFA whose entire accepted language
has two-step provenance (apart from the two fixed initial words), satisfies
G, and excludes the literal even near-full18 shape. -/
theorem original_two_step_normal_form_of_image
    (himage : ExactForwardImages) {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (hseed : M.accepts seedWord) :
    ∃ K : Nat, ∃ P : DFA K,
      Closed P ∧ Safe P ∧ P.accepts seedWord ∧
      (∀ v : Word, P.accepts v ↔ H2 M v) ∧
      ∀ v : Word, P.accepts v →
        Ready v ∧ G v ∧ ¬ NearFull18 v := by
  obtain ⟨K1, A1, h1⟩ := himage (N * 264) (restrict M)
  obtain ⟨K2, A2, h2⟩ := himage K1 A1
  let P : DFA (K2 * 4) := union A2 exceptionDFA
  have hP : ∀ v : Word, P.accepts v ↔ H2 M v := by
    intro v
    change (union A2 exceptionDFA).accepts v ↔ H2 M v
    rw [union_accepts, exception_accepts, exceptionWords_iff]
    constructor
    · rintro (ha2 | (h0 | hfirst))
      · obtain ⟨u, _, hau, hvu⟩ := (h2 v).mp ha2
        obtain ⟨w, hr, haw, huw⟩ := (h1 u).mp hau
        have hmg := (restrict_accepts M w).mp haw
        exact Or.inr (Or.inr
          ⟨w, hr, hmg.1, hmg.2, hvu.trans (congrArg stepWord huw)⟩)
      · exact Or.inl h0
      · exact Or.inr (Or.inl (hfirst.trans seed_step.symm))
    · rintro (h0 | hfirst | ⟨w, hr, ha, hg, hvw⟩)
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr (hfirst.trans seed_step))
      · apply Or.inl
        apply (h2 v).mpr
        refine ⟨stepWord w, ready_step hr, ?_, hvw⟩
        exact (h1 (stepWord w)).mpr
          ⟨w, hr, (restrict_accepts M w).mpr ⟨ha, hg⟩, rfl⟩
  refine ⟨K2 * 4, P, ?_, ?_, (hP seedWord).mpr (Or.inl rfl), hP, ?_⟩
  · intro L q had hp
    apply (hP _).mpr
    have h := H2_step M hc hseed (foldPrefix L q) ((hP _).mp hp)
    rwa [stepWord_foldPrefix had] at h
  · intro L q had hp
    exact hs L q had (H2_subset M hc hseed _ ((hP _).mp hp))
  · intro v hp
    have hv := (hP v).mp hp
    exact ⟨H2_ready M v hv, H2_guarded M v hv, H2_not_nearFull18 M hc hs v hv⟩

#print axioms ready_step
#print axioms nearFull18_foldPrefix_elim
#print axioms H2_ready
#print axioms H2_guarded
#print axioms H2_subset
#print axioms H2_step
#print axioms H2_not_nearFull18
#print axioms original_two_step_normal_form_of_image

end P196.OriginalArithmeticGuard.TwoStepRefinement
