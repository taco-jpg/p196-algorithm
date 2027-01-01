import P196.OriginalCountObserver.CarryParityFactor

/-!
The exact firstNonNine times carry8 observation cannot support an original
closed/safe seed invariant, even when exact pair count and center are retained.
Three physical original steps and four equal-signature substitutions suffice.
The substitutions are abstract identifications, not literal196 orbit steps.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

namespace Agent107.FoldedTransducer.MinimalCarryCountObstruction

open DecimalDigits FoldedDecimal

abbrev Signature := Nat × Nat × Fin 8 × Option Nat

def firstNonNineNext (s a : Nat) : Nat :=
  if s = 0 then
    if a = 9 then 0 else if a < 9 then 1 else 2
  else s

def signature (w : Word) : Signature :=
  (w.pairs.length, w.pairs.foldl firstNonNineNext 0,
    CarryParityFactor.prefixState w, w.center)

def seed : Word := ⟨[7], some 18⟩
def alias1 : Word := ⟨[1], some 18⟩
def output1 : Word := ⟨[3], some 16⟩
def alias2 : Word := ⟨[1], some 16⟩
def output2 : Word := ⟨[3], some 12⟩
def alias3 : Word := ⟨[1], some 12⟩
def output3 : Word := ⟨[3], some 4⟩
def terminal : Word := ⟨[1], some 4⟩

private def rowSource (i : Fin 3) : Word :=
  [alias1, alias2, alias3].getD i.val seed

private def rowTarget (i : Fin 3) : Word :=
  [output1, output2, output3].getD i.val seed

private def width (w : Word) : Nat := CarryParityFactor.width w
private def columns (w : Word) : Nat → Nat := CarryParityFactor.columns w

private def FiniteAdmissible (w : Word) : Prop :=
  0 < width w ∧ 0 < columns w 0 ∧
  (∀ i : Fin (width w), columns w i.val ≤ 18) ∧
  (∀ i : Fin (width w),
    columns w i.val = columns w (width w - 1 - i.val)) ∧
  (∀ i : Fin (width w),
    i.val = width w - 1 - i.val → columns w i.val % 2 = 0)

private instance (w : Word) : Decidable (FiniteAdmissible w) := by
  unfold FiniteAdmissible
  infer_instance

private theorem finite_admissible (w : Word) (h : FiniteAdmissible w) :
    Admissible (width w) (columns w) := by
  refine ⟨h.1, h.2.1, ?_, ?_, ?_⟩
  · intro i hi
    exact h.2.2.1 ⟨i, hi⟩
  · intro i hi
    exact h.2.2.2.1 ⟨i, hi⟩
  · intro i hi he
    exact h.2.2.2.2 ⟨i, hi⟩ he

private theorem rows_checked : ∀ i : Fin 3,
    FiniteAdmissible (rowSource i) ∧
    foldPrefix (width (rowSource i)) (columns (rowSource i)) = rowSource i ∧
    foldPrefix (nextWidth (columns (rowSource i)) (width (rowSource i)))
      (nextColumns (columns (rowSource i)) (width (rowSource i))) = rowTarget i := by
  decide

private theorem terminal_checked :
    FiniteAdmissible terminal ∧
    foldPrefix (width terminal) (columns terminal) = terminal ∧
    (∀ i : Fin (width terminal), columns terminal i.val ≤ 9) := by
  decide

theorem seed_is_original196 :
    foldPrefix 3 (columnSum DecimalWidthGrowth.digits196 3) = seed := by
  decide

theorem three_original_rows : ∀ i : Fin 3,
    Admissible (width (rowSource i)) (columns (rowSource i)) ∧
    foldPrefix (width (rowSource i)) (columns (rowSource i)) = rowSource i ∧
    foldPrefix (nextWidth (columns (rowSource i)) (width (rowSource i)))
      (nextColumns (columns (rowSource i)) (width (rowSource i))) = rowTarget i := by
  intro i
  exact ⟨finite_admissible _ (rows_checked i).1, (rows_checked i).2⟩

theorem four_equal_counted_signatures :
    signature seed = signature alias1 ∧
    signature output1 = signature alias2 ∧
    signature output2 = signature alias3 ∧
    signature output3 = signature terminal := by
  decide

theorem terminal_is_original_bad :
    Admissible (width terminal) (columns terminal) ∧
    BadWord (width terminal) (columns terminal) ∧
    foldPrefix (width terminal) (columns terminal) = terminal := by
  refine ⟨finite_admissible _ terminal_checked.1, ?_, terminal_checked.2.1⟩
  left
  intro i hi
  exact terminal_checked.2.2 ⟨i, hi⟩

/-- Exact count and center do not repair this specific 24-state factor. -/
theorem no_safe_counted_signature_factor
    (P : Word → Prop)
    (hSeed : P seed)
    (hClosed : ∀ (L : Nat) (q : Nat → Nat), Admissible L q →
      P (foldPrefix L q) →
      P (foldPrefix (nextWidth q L) (nextColumns q L)))
    (hSafe : ∀ (L : Nat) (q : Nat → Nat), Admissible L q →
      BadWord L q → ¬ P (foldPrefix L q))
    (hFactor : ∀ v w : Word, signature v = signature w → (P v ↔ P w)) :
    False := by
  have advance : ∀ i : Fin 3, P (rowSource i) → P (rowTarget i) := by
    intro i hi
    have hr := three_original_rows i
    have hs : P (foldPrefix (width (rowSource i)) (columns (rowSource i))) := by
      rw [hr.2.1]
      exact hi
    have ht := hClosed (width (rowSource i)) (columns (rowSource i)) hr.1 hs
    rw [hr.2.2] at ht
    exact ht
  have he := four_equal_counted_signatures
  have h1 : P alias1 := (hFactor seed alias1 he.1).mp hSeed
  have h2 : P output1 := advance ⟨0, by decide⟩ h1
  have h3 : P alias2 := (hFactor output1 alias2 he.2.1).mp h2
  have h4 : P output2 := advance ⟨1, by decide⟩ h3
  have h5 : P alias3 := (hFactor output2 alias3 he.2.2.1).mp h4
  have h6 : P output3 := advance ⟨2, by decide⟩ h5
  have h7 : P terminal := (hFactor output3 terminal he.2.2.2).mp h6
  have hb := terminal_is_original_bad
  have hn := hSafe (width terminal) (columns terminal) hb.1 hb.2.1
  rw [hb.2.2] at hn
  exact hn h7

#print axioms seed_is_original196
#print axioms three_original_rows
#print axioms four_equal_counted_signatures
#print axioms terminal_is_original_bad
#print axioms no_safe_counted_signature_factor

end Agent107.FoldedTransducer.MinimalCarryCountObstruction
