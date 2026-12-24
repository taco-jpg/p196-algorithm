import P196.Periodic.Bulk.ConditionalInterface124.ThirdColumn

/-!
Exact width-six obstruction for the fixed 124-phase U5 clock and its five cuts.
The row recurrence is derived from six actual decimal `ColumnStep`s.  The
phase-80 prefix is supplied by the existing three-column core theorem.
The seven-step finite check uses physical carry endpoints, overflow, growth lag,
coefficient bounds, and positive leading coefficient; it uses no exterior guard.
-/

namespace U5WidthSix

open Agent120.Neutral DecimalColumnEncoding DecimalColumnReachability

set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

/-- Six actual exterior columns joining the root to one fixed U5 cut. -/
structure SixColumns (j : Fin 5) where
  middle : Fin 5 → Interface 124
  column : Fin 6 → Fin 124 → Fin 19
  step₀ : ColumnStep U5Cuts.growth (root U5Cuts.growth) (middle 0) (column 0)
  step₁ : ColumnStep U5Cuts.growth (middle 0) (middle 1) (column 1)
  step₂ : ColumnStep U5Cuts.growth (middle 1) (middle 2) (column 2)
  step₃ : ColumnStep U5Cuts.growth (middle 2) (middle 3) (column 3)
  step₄ : ColumnStep U5Cuts.growth (middle 3) (middle 4) (column 4)
  step₅ : ColumnStep U5Cuts.growth (middle 4) (U5Cuts.cut j) (column 5)

def row {j : Fin 5} (p : SixColumns j) (t : Fin 124) : List Nat :=
  List.ofFn (fun i : Fin 6 => (p.column i t).val)

theorem row_explicit {j : Fin 5} (p : SixColumns j) (t : Fin 124) :
    row p t = [(p.column 0 t).val, (p.column 1 t).val, (p.column 2 t).val,
      (p.column 3 t).val, (p.column 4 t).val, (p.column 5 t).val] := rfl

def upper (j : Fin 5) (t : Fin 124) (B : List Nat) : List Nat :=
  (norm 10 B.reverse (carry ((U5Cuts.cut j).high t))).1.reverse

def daughter (j : Fin 5) (t : Fin 124) (B : List Nat) : List Nat :=
  List.zipWith (· + ·) (norm 10 B 0).1
    (if U5Cuts.growth t then 1 :: (upper j t B).take 5 else upper j t B)

def RowValid (j : Fin 5) (t : Fin 124) (B : List Nat) : Prop :=
  B.length = 6 ∧ B.all (fun x => decide (x < 19)) = true ∧ 0 < B.getD 0 0 ∧
  (norm 10 B 0).2 = carry ((U5Cuts.cut j).low t) ∧
  (norm 10 B.reverse (carry ((U5Cuts.cut j).high t))).2 = carry (U5Cuts.growth t) ∧
  (U5Cuts.growth t = true → (upper j t B).getD 5 0 = ((U5Cuts.cut j).lag t).val)

instance rowValid_decidable (j : Fin 5) (t : Fin 124) (B : List Nat) :
    Decidable (RowValid j t B) := by
  unfold RowValid
  infer_instance

def rowOK (j : Fin 5) (t : Fin 124) (B : List Nat) : Bool := decide (RowValid j t B)

def windowOK (j : Fin 5) : Nat → Fin 124 → List Nat → Bool
  | 0, _, _ => true
  | n + 1, t, B => rowOK j t B && windowOK j n (nextPhase t) (daughter j t B)

def lowDigits {j : Fin 5} (p : SixColumns j) (t : Fin 124) : List Nat :=
  [(p.column 0 t).val % 10,
   ((p.column 1 t).val + carry ((p.middle 0).low t)) % 10,
   ((p.column 2 t).val + carry ((p.middle 1).low t)) % 10,
   ((p.column 3 t).val + carry ((p.middle 2).low t)) % 10,
   ((p.column 4 t).val + carry ((p.middle 3).low t)) % 10,
   ((p.column 5 t).val + carry ((p.middle 4).low t)) % 10]

def highDigits {j : Fin 5} (p : SixColumns j) (t : Fin 124) : List Nat :=
  [((p.column 0 t).val + carry ((p.middle 0).high t)) % 10,
   ((p.column 1 t).val + carry ((p.middle 1).high t)) % 10,
   ((p.column 2 t).val + carry ((p.middle 2).high t)) % 10,
   ((p.column 3 t).val + carry ((p.middle 3).high t)) % 10,
   ((p.column 4 t).val + carry ((p.middle 4).high t)) % 10,
   ((p.column 5 t).val + carry ((U5Cuts.cut j).high t)) % 10]

theorem lower_normalization {j : Fin 5} (p : SixColumns j) (t : Fin 124) :
    norm 10 (row p t) 0 = (lowDigits p t, carry ((U5Cuts.cut j).low t)) := by
  have h₀ : (p.column 0 t).val / 10 = carry ((p.middle 0).low t) := by
    simpa only [root, carry, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] using (p.step₀ t).1
  have h₁ := (p.step₁ t).1
  have h₂ := (p.step₂ t).1
  have h₃ := (p.step₃ t).1
  have h₄ := (p.step₄ t).1
  have h₅ := (p.step₅ t).1
  simp only [row_explicit, norm, Nat.add_zero, h₀, h₁, h₂, h₃, h₄, h₅, lowDigits]

theorem upper_normalization {j : Fin 5} (p : SixColumns j) (t : Fin 124) :
    norm 10 (row p t).reverse (carry ((U5Cuts.cut j).high t)) =
      ((highDigits p t).reverse, carry (U5Cuts.growth t)) := by
  have h₀ : ((p.column 0 t).val + carry ((p.middle 0).high t)) / 10 =
      carry (U5Cuts.growth t) := (p.step₀ t).2.1
  have h₁ := (p.step₁ t).2.1
  have h₂ := (p.step₂ t).2.1
  have h₃ := (p.step₃ t).2.1
  have h₄ := (p.step₄ t).2.1
  have h₅ := (p.step₅ t).2.1
  simp only [row_explicit, highDigits, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, norm, h₅, h₄, h₃, h₂, h₁, h₀]

/-- All physical checks follow from the six columns; no row recurrence is assumed. -/
theorem actual_row_valid {j : Fin 5} (p : SixColumns j) (t : Fin 124) :
    RowValid j t (row p t) := by
  refine ⟨by simp [row], ?_, ?_, ?_, ?_, ?_⟩
  · apply List.all_eq_true.mpr
    intro x hx
    change x ∈ List.ofFn (fun i : Fin 6 => (p.column i t).val) at hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    simp only [decide_eq_true_eq]
    exact (p.column i t).isLt
  · rw [row_explicit]
    change 0 < (p.column 0 t).val
    rw [U5RootUnique.root_column_unique (p.middle 0) (p.column 0) p.step₀ t]
    exact (U5SecondColumn.first_bounds t).1
  · rw [lower_normalization]
  · rw [upper_normalization]
  · intro hg
    have h := (p.step₅ t).2.2.1 hg
    simpa [upper, upper_normalization, highDigits] using h.symm

/-- The computed next row is exactly the row of the six physical columns. -/
theorem actual_daughter {j : Fin 5} (p : SixColumns j) (t : Fin 124) :
    row p (nextPhase t) = daughter j t (row p t) := by
  have h₀ := (p.step₀ t).2.2.2
  have h₁ := (p.step₁ t).2.2.2
  have h₂ := (p.step₂ t).2.2.2
  have h₃ := (p.step₃ t).2.2.2
  have h₄ := (p.step₄ t).2.2.2
  have h₅ := (p.step₅ t).2.2.2
  cases hg : U5Cuts.growth t with
  | false =>
    rw [row_explicit, h₀, h₁, h₂, h₃, h₄, h₅]
    simp only [daughter, upper, lower_normalization, upper_normalization, List.reverse_reverse]
    simp [lowDigits, highDigits, hg, root, carry, List.zipWith]
  | true =>
    rw [(p.step₀ t).2.2.1 hg] at h₁
    rw [(p.step₁ t).2.2.1 hg] at h₂
    rw [(p.step₂ t).2.2.1 hg] at h₃
    rw [(p.step₃ t).2.2.1 hg] at h₄
    rw [(p.step₄ t).2.2.1 hg] at h₅
    rw [row_explicit, h₀, h₁, h₂, h₃, h₄, h₅]
    simp only [daughter, upper, lower_normalization, upper_normalization, List.reverse_reverse]
    simp [lowDigits, highDigits, hg, root, carry, List.zipWith]

theorem actual_window {j : Fin 5} (p : SixColumns j) (n : Nat) (t : Fin 124) :
    windowOK j n t (row p t) = true := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [windowOK, Bool.and_eq_true]
    constructor
    · simpa only [rowOK, decide_eq_true_eq] using actual_row_valid p t
    · rw [← actual_daughter p t]
      exact ih (nextPhase t)

def seedRow (a b c : Fin 19) : List Nat := [9, 9, 9, a.val, b.val, c.val]

theorem phase_eighty_row {j : Fin 5} (p : SixColumns j) :
    row p 80 = seedRow (p.column 3 80) (p.column 4 80) (p.column 5 80) := by
  obtain ⟨h₀, h₁, h₂⟩ := U5ThirdColumn.phase_eighty_values
    (p.middle 0) (p.middle 1) (p.middle 2) (p.column 0) (p.column 1) (p.column 2)
    p.step₀ p.step₁ p.step₂
  simp only [row_explicit, seedRow, h₀, h₁, h₂]

private theorem checked_first_block : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 0 b c) = false := by
  decide +kernel

#print axioms actual_row_valid
#print axioms actual_daughter
#print axioms actual_window


/-! The finite rejection checks are split by cut and first suffix coefficient. -/

private theorem checked_cut0_a01 : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 1 b c) = false := by decide +kernel

private theorem checked_cut0_a02 : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 2 b c) = false := by decide +kernel

private theorem checked_cut0_a03 : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 3 b c) = false := by decide +kernel

private theorem checked_cut0_a04 : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 4 b c) = false := by decide +kernel

private theorem checked_cut0_a05 : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 5 b c) = false := by decide +kernel

private theorem checked_cut0_a06 : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 6 b c) = false := by decide +kernel

private theorem checked_cut0_a07 : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 7 b c) = false := by decide +kernel

private theorem checked_cut0_a08 : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 8 b c) = false := by decide +kernel

private theorem checked_cut0_a09 : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 9 b c) = false := by decide +kernel

private theorem checked_cut0_a10 : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 10 b c) = false := by decide +kernel

private theorem checked_cut0_a11 : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 11 b c) = false := by decide +kernel

private theorem checked_cut0_a12 : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 12 b c) = false := by decide +kernel

private theorem checked_cut0_a13 : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 13 b c) = false := by decide +kernel

private theorem checked_cut0_a14 : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 14 b c) = false := by decide +kernel

private theorem checked_cut0_a15 : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 15 b c) = false := by decide +kernel

private theorem checked_cut0_a16 : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 16 b c) = false := by decide +kernel

private theorem checked_cut0_a17 : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 17 b c) = false := by decide +kernel

private theorem checked_cut0_a18 : ∀ b c : Fin 19,
    windowOK 0 7 80 (seedRow 18 b c) = false := by decide +kernel

private theorem checked_cut1_a00 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 0 b c) = false := by decide +kernel

private theorem checked_cut1_a01 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 1 b c) = false := by decide +kernel

private theorem checked_cut1_a02 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 2 b c) = false := by decide +kernel

private theorem checked_cut1_a03 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 3 b c) = false := by decide +kernel

private theorem checked_cut1_a04 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 4 b c) = false := by decide +kernel

private theorem checked_cut1_a05 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 5 b c) = false := by decide +kernel

private theorem checked_cut1_a06 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 6 b c) = false := by decide +kernel

private theorem checked_cut1_a07 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 7 b c) = false := by decide +kernel

private theorem checked_cut1_a08 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 8 b c) = false := by decide +kernel

private theorem checked_cut1_a09 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 9 b c) = false := by decide +kernel

private theorem checked_cut1_a10 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 10 b c) = false := by decide +kernel

private theorem checked_cut1_a11 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 11 b c) = false := by decide +kernel

private theorem checked_cut1_a12 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 12 b c) = false := by decide +kernel

private theorem checked_cut1_a13 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 13 b c) = false := by decide +kernel

private theorem checked_cut1_a14 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 14 b c) = false := by decide +kernel

private theorem checked_cut1_a15 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 15 b c) = false := by decide +kernel

private theorem checked_cut1_a16 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 16 b c) = false := by decide +kernel

private theorem checked_cut1_a17 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 17 b c) = false := by decide +kernel

private theorem checked_cut1_a18 : ∀ b c : Fin 19,
    windowOK 1 7 80 (seedRow 18 b c) = false := by decide +kernel

private theorem checked_cut2_a00 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 0 b c) = false := by decide +kernel

private theorem checked_cut2_a01 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 1 b c) = false := by decide +kernel

private theorem checked_cut2_a02 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 2 b c) = false := by decide +kernel

private theorem checked_cut2_a03 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 3 b c) = false := by decide +kernel

private theorem checked_cut2_a04 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 4 b c) = false := by decide +kernel

private theorem checked_cut2_a05 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 5 b c) = false := by decide +kernel

private theorem checked_cut2_a06 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 6 b c) = false := by decide +kernel

private theorem checked_cut2_a07 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 7 b c) = false := by decide +kernel

private theorem checked_cut2_a08 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 8 b c) = false := by decide +kernel

private theorem checked_cut2_a09 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 9 b c) = false := by decide +kernel

private theorem checked_cut2_a10 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 10 b c) = false := by decide +kernel

private theorem checked_cut2_a11 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 11 b c) = false := by decide +kernel

private theorem checked_cut2_a12 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 12 b c) = false := by decide +kernel

private theorem checked_cut2_a13 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 13 b c) = false := by decide +kernel

private theorem checked_cut2_a14 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 14 b c) = false := by decide +kernel

private theorem checked_cut2_a15 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 15 b c) = false := by decide +kernel

private theorem checked_cut2_a16 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 16 b c) = false := by decide +kernel

private theorem checked_cut2_a17 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 17 b c) = false := by decide +kernel

private theorem checked_cut2_a18 : ∀ b c : Fin 19,
    windowOK 2 7 80 (seedRow 18 b c) = false := by decide +kernel

private theorem checked_cut3_a00 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 0 b c) = false := by decide +kernel

private theorem checked_cut3_a01 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 1 b c) = false := by decide +kernel

private theorem checked_cut3_a02 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 2 b c) = false := by decide +kernel

private theorem checked_cut3_a03 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 3 b c) = false := by decide +kernel

private theorem checked_cut3_a04 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 4 b c) = false := by decide +kernel

private theorem checked_cut3_a05 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 5 b c) = false := by decide +kernel

private theorem checked_cut3_a06 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 6 b c) = false := by decide +kernel

private theorem checked_cut3_a07 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 7 b c) = false := by decide +kernel

private theorem checked_cut3_a08 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 8 b c) = false := by decide +kernel

private theorem checked_cut3_a09 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 9 b c) = false := by decide +kernel

private theorem checked_cut3_a10 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 10 b c) = false := by decide +kernel

private theorem checked_cut3_a11 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 11 b c) = false := by decide +kernel

private theorem checked_cut3_a12 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 12 b c) = false := by decide +kernel

private theorem checked_cut3_a13 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 13 b c) = false := by decide +kernel

private theorem checked_cut3_a14 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 14 b c) = false := by decide +kernel

private theorem checked_cut3_a15 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 15 b c) = false := by decide +kernel

private theorem checked_cut3_a16 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 16 b c) = false := by decide +kernel

private theorem checked_cut3_a17 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 17 b c) = false := by decide +kernel

private theorem checked_cut3_a18 : ∀ b c : Fin 19,
    windowOK 3 7 80 (seedRow 18 b c) = false := by decide +kernel

private theorem checked_cut4_a00 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 0 b c) = false := by decide +kernel

private theorem checked_cut4_a01 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 1 b c) = false := by decide +kernel

private theorem checked_cut4_a02 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 2 b c) = false := by decide +kernel

private theorem checked_cut4_a03 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 3 b c) = false := by decide +kernel

private theorem checked_cut4_a04 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 4 b c) = false := by decide +kernel

private theorem checked_cut4_a05 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 5 b c) = false := by decide +kernel

private theorem checked_cut4_a06 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 6 b c) = false := by decide +kernel

private theorem checked_cut4_a07 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 7 b c) = false := by decide +kernel

private theorem checked_cut4_a08 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 8 b c) = false := by decide +kernel

private theorem checked_cut4_a09 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 9 b c) = false := by decide +kernel

private theorem checked_cut4_a10 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 10 b c) = false := by decide +kernel

private theorem checked_cut4_a11 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 11 b c) = false := by decide +kernel

private theorem checked_cut4_a12 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 12 b c) = false := by decide +kernel

private theorem checked_cut4_a13 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 13 b c) = false := by decide +kernel

private theorem checked_cut4_a14 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 14 b c) = false := by decide +kernel

private theorem checked_cut4_a15 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 15 b c) = false := by decide +kernel

private theorem checked_cut4_a16 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 16 b c) = false := by decide +kernel

private theorem checked_cut4_a17 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 17 b c) = false := by decide +kernel

private theorem checked_cut4_a18 : ∀ b c : Fin 19,
    windowOK 4 7 80 (seedRow 18 b c) = false := by decide +kernel

private theorem checked_cut0 (a b c : Fin 19) :
    windowOK 0 7 80 (seedRow a b c) = false := by
  rcases a with ⟨a, ha⟩
  match a with
  | 0 => exact checked_first_block b c
  | 1 => exact checked_cut0_a01 b c
  | 2 => exact checked_cut0_a02 b c
  | 3 => exact checked_cut0_a03 b c
  | 4 => exact checked_cut0_a04 b c
  | 5 => exact checked_cut0_a05 b c
  | 6 => exact checked_cut0_a06 b c
  | 7 => exact checked_cut0_a07 b c
  | 8 => exact checked_cut0_a08 b c
  | 9 => exact checked_cut0_a09 b c
  | 10 => exact checked_cut0_a10 b c
  | 11 => exact checked_cut0_a11 b c
  | 12 => exact checked_cut0_a12 b c
  | 13 => exact checked_cut0_a13 b c
  | 14 => exact checked_cut0_a14 b c
  | 15 => exact checked_cut0_a15 b c
  | 16 => exact checked_cut0_a16 b c
  | 17 => exact checked_cut0_a17 b c
  | 18 => exact checked_cut0_a18 b c
  | n + 19 => omega

private theorem checked_cut1 (a b c : Fin 19) :
    windowOK 1 7 80 (seedRow a b c) = false := by
  rcases a with ⟨a, ha⟩
  match a with
  | 0 => exact checked_cut1_a00 b c
  | 1 => exact checked_cut1_a01 b c
  | 2 => exact checked_cut1_a02 b c
  | 3 => exact checked_cut1_a03 b c
  | 4 => exact checked_cut1_a04 b c
  | 5 => exact checked_cut1_a05 b c
  | 6 => exact checked_cut1_a06 b c
  | 7 => exact checked_cut1_a07 b c
  | 8 => exact checked_cut1_a08 b c
  | 9 => exact checked_cut1_a09 b c
  | 10 => exact checked_cut1_a10 b c
  | 11 => exact checked_cut1_a11 b c
  | 12 => exact checked_cut1_a12 b c
  | 13 => exact checked_cut1_a13 b c
  | 14 => exact checked_cut1_a14 b c
  | 15 => exact checked_cut1_a15 b c
  | 16 => exact checked_cut1_a16 b c
  | 17 => exact checked_cut1_a17 b c
  | 18 => exact checked_cut1_a18 b c
  | n + 19 => omega

private theorem checked_cut2 (a b c : Fin 19) :
    windowOK 2 7 80 (seedRow a b c) = false := by
  rcases a with ⟨a, ha⟩
  match a with
  | 0 => exact checked_cut2_a00 b c
  | 1 => exact checked_cut2_a01 b c
  | 2 => exact checked_cut2_a02 b c
  | 3 => exact checked_cut2_a03 b c
  | 4 => exact checked_cut2_a04 b c
  | 5 => exact checked_cut2_a05 b c
  | 6 => exact checked_cut2_a06 b c
  | 7 => exact checked_cut2_a07 b c
  | 8 => exact checked_cut2_a08 b c
  | 9 => exact checked_cut2_a09 b c
  | 10 => exact checked_cut2_a10 b c
  | 11 => exact checked_cut2_a11 b c
  | 12 => exact checked_cut2_a12 b c
  | 13 => exact checked_cut2_a13 b c
  | 14 => exact checked_cut2_a14 b c
  | 15 => exact checked_cut2_a15 b c
  | 16 => exact checked_cut2_a16 b c
  | 17 => exact checked_cut2_a17 b c
  | 18 => exact checked_cut2_a18 b c
  | n + 19 => omega

private theorem checked_cut3 (a b c : Fin 19) :
    windowOK 3 7 80 (seedRow a b c) = false := by
  rcases a with ⟨a, ha⟩
  match a with
  | 0 => exact checked_cut3_a00 b c
  | 1 => exact checked_cut3_a01 b c
  | 2 => exact checked_cut3_a02 b c
  | 3 => exact checked_cut3_a03 b c
  | 4 => exact checked_cut3_a04 b c
  | 5 => exact checked_cut3_a05 b c
  | 6 => exact checked_cut3_a06 b c
  | 7 => exact checked_cut3_a07 b c
  | 8 => exact checked_cut3_a08 b c
  | 9 => exact checked_cut3_a09 b c
  | 10 => exact checked_cut3_a10 b c
  | 11 => exact checked_cut3_a11 b c
  | 12 => exact checked_cut3_a12 b c
  | 13 => exact checked_cut3_a13 b c
  | 14 => exact checked_cut3_a14 b c
  | 15 => exact checked_cut3_a15 b c
  | 16 => exact checked_cut3_a16 b c
  | 17 => exact checked_cut3_a17 b c
  | 18 => exact checked_cut3_a18 b c
  | n + 19 => omega

private theorem checked_cut4 (a b c : Fin 19) :
    windowOK 4 7 80 (seedRow a b c) = false := by
  rcases a with ⟨a, ha⟩
  match a with
  | 0 => exact checked_cut4_a00 b c
  | 1 => exact checked_cut4_a01 b c
  | 2 => exact checked_cut4_a02 b c
  | 3 => exact checked_cut4_a03 b c
  | 4 => exact checked_cut4_a04 b c
  | 5 => exact checked_cut4_a05 b c
  | 6 => exact checked_cut4_a06 b c
  | 7 => exact checked_cut4_a07 b c
  | 8 => exact checked_cut4_a08 b c
  | 9 => exact checked_cut4_a09 b c
  | 10 => exact checked_cut4_a10 b c
  | 11 => exact checked_cut4_a11 b c
  | 12 => exact checked_cut4_a12 b c
  | 13 => exact checked_cut4_a13 b c
  | 14 => exact checked_cut4_a14 b c
  | 15 => exact checked_cut4_a15 b c
  | 16 => exact checked_cut4_a16 b c
  | 17 => exact checked_cut4_a17 b c
  | 18 => exact checked_cut4_a18 b c
  | n + 19 => omega

/-- Every possible suffix after the forced phase-80 prefix fails within seven physical steps. -/
theorem all_seeds_reject (j : Fin 5) (a b c : Fin 19) :
    windowOK j 7 80 (seedRow a b c) = false := by
  rcases j with ⟨j, hj⟩
  match j with
  | 0 => exact checked_cut0 a b c
  | 1 => exact checked_cut1 a b c
  | 2 => exact checked_cut2 a b c
  | 3 => exact checked_cut3 a b c
  | 4 => exact checked_cut4 a b c
  | n + 5 => omega

/-- Six actual physical columns to a fixed cut contradict the finite obstruction. -/
theorem no_six_columns (j : Fin 5) (p : SixColumns j) : False := by
  have h := actual_window p 7 80
  rw [phase_eighty_row, all_seeds_reject] at h
  cases h

theorem six_columns_of_reachable (j : Fin 5)
    (h : Reachable U5Cuts.growth 6 (U5Cuts.cut j)) : Nonempty (SixColumns j) := by
  cases h with
  | @append _ m₄ _ c₅ h₅ s₅ _ =>
    cases h₅ with
    | @append _ m₃ _ c₄ h₄ s₄ _ =>
      cases h₄ with
      | @append _ m₂ _ c₃ h₃ s₃ _ =>
        cases h₃ with
        | @append _ m₁ _ c₂ h₂ s₂ _ =>
          cases h₂ with
          | @append _ m₀ _ c₁ h₁ s₁ _ =>
            cases h₁ with
            | append c₀ h₀ s₀ _ =>
              cases h₀ with
              | zero =>
                exact ⟨{
                  middle := fun i => match i.val with
                    | 0 => m₀ | 1 => m₁ | 2 => m₂ | 3 => m₃ | _ => m₄
                  column := fun i => match i.val with
                    | 0 => c₀ | 1 => c₁ | 2 => c₂ | 3 => c₃ | 4 => c₄ | _ => c₅
                  step₀ := s₀
                  step₁ := s₁
                  step₂ := s₂
                  step₃ := s₃
                  step₄ := s₄
                  step₅ := s₅ }⟩

/-- No exact width-six rooted path reaches any U5 cut; no safety guard is assumed. -/
theorem no_width_six_cut (j : Fin 5) : ¬ Reachable U5Cuts.growth 6 (U5Cuts.cut j) := by
  intro h
  obtain ⟨p⟩ := six_columns_of_reachable j h
  exact no_six_columns j p

/-- Existing bulk-column padding extends any shorter positive width to six. -/
theorem no_positive_width_le_six_cut (j : Fin 5) (width : Nat)
    (positive : 0 < width) (bounded : width ≤ 6) :
    ¬ Reachable U5Cuts.growth width (U5Cuts.cut j) := by
  intro h
  have hp := U5Cuts.reachable_advance j width positive h (6 - width)
  have hw : width + (6 - width) = 6 := by omega
  rw [hw] at hp
  exact no_width_six_cut (U5Cuts.advance j (6 - width)) hp

#print axioms all_seeds_reject
#print axioms no_six_columns
#print axioms no_width_six_cut
#print axioms no_positive_width_le_six_cut

end U5WidthSix
