import P196.Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel
import P196.Agent107FoldedTransducer.Agent107TransducerDefs
import P196.Original196ModElevenHistoryDomain

/-!
One explicit original-map image of the already fixed initial folded word.
The width42 symmetric candidate was supplied by Root and checked as one
fixed physical candidate, without a width search or a new temporal window.
The numeric realization in the original example remains a nonimage.
All declarations are source-only and have not been elaborated here.
-/

namespace Direct196Nongrowth.TwoEntrySelectorInitialFoldedImage

open Lychrel196 DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent107.FoldedTransducer.ModElevenHistoryDomain
open Direct196Nongrowth.TwoEntrySelectorPhysicalCountermodel
open Direct196Nongrowth.TwoEntryOriginalStartSelectorImages

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def initialPredecessorColumns (i : Nat) : Nat :=
  ([1, 10, 9, 2, 15, 2, 9, 10, 1, 0, 0, 1, 10, 9, 2, 15, 2, 9, 10, 1, 0, 0, 1, 10, 9, 2, 15, 2, 9, 10, 1, 0, 0, 1, 10, 9, 2, 15, 2, 9, 10, 1] : List Nat).getD i 0

private theorem fixed_fold_width (N : Nat) (r : Nat → Nat)
    (heq : foldPrefix N r = foldPrefix 42 (exampleColumns 0)) :
    N = 42 := by
  have hp := congrArg (fun w : Word => w.pairs.length) heq
  change (List.ofFn (fun i : Fin (N / 2) => r i.val)).length =
    (List.ofFn (fun i : Fin 21 => exampleColumns 0 i.val)).length at hp
  simp only [List.length_ofFn] at hp
  have hc := congrArg Word.center heq
  change inputCenter N r = none at hc
  have heven : N % 2 = 0 := by
    by_cases hn : N % 2 = 0
    · exact hn
    · have hf : (some (r (N / 2)) : Option Nat) = none := by
        simpa only [inputCenter, if_neg hn] using hc
      cases hf
  have hd := Nat.mod_add_div N 2
  omega

/-- Both possible source widths retain their genuine center conditions. -/
theorem initial_image_width_cases
    (L : Nat) (q : Nat → Nat) (ha : Admissible L q)
    (heq : foldPrefix (nextWidth q L) (nextColumns q L) =
      foldPrefix 42 (exampleColumns 0)) :
    inputCenter (nextWidth q L) (nextColumns q L) = none ∧
    ((L = 42 ∧ carry q L = 0 ∧ inputCenter L q = none) ∨
      (L = 41 ∧ carry q L = 1 ∧
        ∃ c : Nat, c ≤ 18 ∧ c % 2 = 0 ∧ inputCenter L q = some c)) := by
  have hw := fixed_fold_width (nextWidth q L) (nextColumns q L) heq
  have htarget : inputCenter (nextWidth q L) (nextColumns q L) = none := by
    rw [hw]
    rfl
  refine ⟨htarget, ?_⟩
  by_cases hz : carry q L = 0
  · have hL : L = 42 := by
      simpa only [nextWidth, if_pos hz] using hw
    subst L
    exact Or.inl ⟨rfl, hz, rfl⟩
  · have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
    have hend : carry q L = 1 := by omega
    have hnext : L + 1 = 42 := by
      simpa only [nextWidth, if_neg hz] using hw
    have hL : L = 41 := by omega
    subst L
    exact Or.inr ⟨rfl, hend, q 20,
      ha.2.2.1 20 (by decide),
      ha.2.2.2.2 20 (by decide) (by decide), rfl⟩

theorem initial_predecessor_admissible :
    Admissible 42 initialPredecessorColumns := by
  have hb : ∀ i : Fin 42, initialPredecessorColumns i.val ≤ 18 := by decide
  have hs : ∀ i : Fin 42,
      initialPredecessorColumns i.val =
        initialPredecessorColumns (42 - 1 - i.val) := by decide
  have hc : ∀ i : Fin 42, i.val = 42 - 1 - i.val →
      initialPredecessorColumns i.val % 2 = 0 := by decide
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · intro i hi
    exact hb ⟨i, hi⟩
  · intro i hi
    exact hs ⟨i, hi⟩
  · intro i hi heq
    exact hc ⟨i, hi⟩ heq

/-- Every coefficient, the true center, width, and full mod11 value are retained. -/
theorem initial_predecessor_physical_image :
    carry initialPredecessorColumns 42 = 0 ∧
    inputCenter 42 initialPredecessorColumns = none ∧
    nextWidth initialPredecessorColumns 42 = 42 ∧
    (∀ i, i < 42 →
      nextColumns initialPredecessorColumns 42 i = exampleColumns 0 i) ∧
    foldPrefix (nextWidth initialPredecessorColumns 42)
      (nextColumns initialPredecessorColumns 42) =
        foldPrefix 42 (exampleColumns 0) ∧
    value initialPredecessorColumns 42 % 11 = 0 := by
  have hf : ∀ i : Fin 42,
      nextColumns initialPredecessorColumns 42 i.val =
        exampleColumns 0 i.val := by decide
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hf ⟨i, hi⟩

/-- The literal original transducer accepts the same full witness. -/
theorem initial_predecessor_original_path :
    Accepts 42 initialPredecessorColumns (actualState 42 initialPredecessorColumns) ∧
    pathOutput 42 initialPredecessorColumns (actualState 42 initialPredecessorColumns) =
      foldPrefix 42 (exampleColumns 0) := by
  have ht : ∀ i : Fin 21,
      Transition (actualState 42 initialPredecessorColumns i.val)
        (initialPredecessorColumns i.val)
        (actualState 42 initialPredecessorColumns (i.val + 1)) := by decide
  refine ⟨?_, by decide⟩
  refine ⟨⟨0, by decide, by decide⟩, ?_, by decide⟩
  intro i hi
  exact ht ⟨i, hi⟩

theorem initial_folded_mod_eleven_image :
    ModElevenImage (foldPrefix 42 (exampleColumns 0)) := by
  rcases initial_predecessor_physical_image with
    ⟨hcarry, hcenter, hwidth, hfull, himage, hzero⟩
  exact ⟨42, initialPredecessorColumns, initial_predecessor_admissible,
    hzero, himage⟩

theorem initial_folded_history_domain :
    HistoryDomain (foldPrefix 42 (exampleColumns 0)) :=
  Or.inr initial_folded_mod_eleven_image

/-- The unchanged physical countermodel and numeric nonimage remain first-class. -/
theorem initial_folded_image_boundary :
    PhysicalWindow exampleValue exampleWidth exampleDigits 111 ∧
    (LocalSelectorAntecedent exampleValue exampleWidth exampleDigits 111 ∧
      StartSelectorImages 43 43 (exampleColumns 3)
        (exampleColumns 4) (exampleColumns 5) ∧
      carry (exampleColumns 5) 40 = 0 ∧ exampleColumns 5 3 = 2) ∧
    Admissible 42 initialPredecessorColumns ∧
    ModElevenImage (foldPrefix 42 (exampleColumns 0)) ∧
    HistoryDomain (foldPrefix 42 (exampleColumns 0)) ∧
    (∀ n : Nat, step n ≠ exampleValue 0) := by
  exact ⟨example_physical_window, example_selector_countermodel,
    initial_predecessor_admissible, initial_folded_mod_eleven_image,
    initial_folded_history_domain, example_initial_not_step⟩

#print axioms initialPredecessorColumns
#print axioms initial_image_width_cases
#print axioms initial_predecessor_admissible
#print axioms initial_predecessor_physical_image
#print axioms initial_predecessor_original_path
#print axioms initial_folded_mod_eleven_image
#print axioms initial_folded_history_domain
#print axioms initial_folded_image_boundary

end Direct196Nongrowth.TwoEntrySelectorInitialFoldedImage
