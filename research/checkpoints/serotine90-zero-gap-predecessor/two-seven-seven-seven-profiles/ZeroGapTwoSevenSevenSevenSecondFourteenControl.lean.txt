import P196.Foundations.LychrelDigitSums

/-!
Exact positive trace39082 ->67175 ->124351 with growing2777 second14.
Only this supplied numeric/physical example is certified.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def seedDigits : Nat → Nat
  | 0 => 2
  | 1 => 8
  | 2 => 0
  | 3 => 9
  | 4 => 3
  | _ => 0

def middleDigits : Nat → Nat
  | 0 => 5
  | 1 => 7
  | 2 => 1
  | 3 => 7
  | 4 => 6
  | _ => 0

def finalDigits : Nat → Nat
  | 0 => 1
  | 1 => 5
  | 2 => 3
  | 3 => 4
  | 4 => 2
  | 5 => 1
  | _ => 0

def seedColumns : Nat → Nat
  | 0 => 5
  | 1 => 17
  | 2 => 0
  | 3 => 17
  | 4 => 5
  | _ => 0

def middleColumns : Nat → Nat
  | 0 => 11
  | 1 => 14
  | 2 => 2
  | 3 => 14
  | 4 => 11
  | _ => 0

def finalColumns : Nat → Nat
  | 0 => 2
  | 1 => 7
  | 2 => 7
  | 3 => 7
  | 4 => 7
  | 5 => 2
  | _ => 0

private theorem checked_seed (i : Nat) (hi : i < 5) :
    seedDigits i ≤ 9 ∧
    columnSum seedDigits 5 i = seedColumns i ∧
    DecimalDigits.output seedColumns i = middleDigits i ∧
    nextColumns seedColumns 5 i = middleColumns i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem checked_middle (i : Nat) (hi : i < 5) :
    middleDigits i ≤ 9 ∧
    columnSum middleDigits 5 i = middleColumns i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem checked_final (i : Nat) (hi : i < 6) :
    finalDigits i ≤ 9 ∧
    columnSum finalDigits 6 i = finalColumns i ∧
    DecimalDigits.extended middleColumns 5 i = finalDigits i ∧
    nextColumns middleColumns 5 i = finalColumns i := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem canonical_seed : Canonical 39082 seedDigits 5 := by
  exact ⟨by decide, fun i hi => (checked_seed i hi).1, by decide, by decide⟩

private theorem canonical_middle : Canonical 67175 middleDigits 5 := by
  exact ⟨by decide, fun i hi => (checked_middle i hi).1, by decide, by decide⟩

private theorem canonical_final : Canonical 124351 finalDigits 6 := by
  exact ⟨by decide, fun i hi => (checked_final i hi).1, by decide, by decide⟩

private theorem numeric_steps :
    Lychrel196.step 39082 = 67175 ∧
    Lychrel196.step 67175 = 124351 := by
  constructor <;> decide

/-- An explicit positive-seed counterexample to a forced second5 claim.
No original196 occurrence or further predecessor/successor history is asserted. -/
theorem growing_two_seven_seven_seven_second_fourteen_control :
    0 < 39082 ∧
    Lychrel196.step 39082 = 67175 ∧
    Lychrel196.step 67175 = 124351 ∧
    Canonical 39082 seedDigits 5 ∧
    Canonical 67175 middleDigits 5 ∧
    Canonical 124351 finalDigits 6 ∧
    (∀ i, i < 5 → columnSum seedDigits 5 i = seedColumns i) ∧
    (∀ i, i < 5 → columnSum middleDigits 5 i = middleColumns i) ∧
    (∀ i, i < 6 → columnSum finalDigits 6 i = finalColumns i) ∧
    Admissible 5 seedColumns ∧
    Admissible 5 middleColumns ∧
    Admissible 6 finalColumns ∧
    DecimalDigits.carry seedColumns 5 = 0 ∧
    DecimalDigits.carry middleColumns 5 = 1 ∧
    nextWidth seedColumns 5 = 5 ∧
    nextWidth middleColumns 5 = 6 ∧
    (∀ i, i < 5 → DecimalDigits.output seedColumns i = middleDigits i) ∧
    (∀ i, i < 6 → DecimalDigits.extended middleColumns 5 i = finalDigits i) ∧
    (∀ i, i < 5 → nextColumns seedColumns 5 i = middleColumns i) ∧
    (∀ i, i < 6 → nextColumns middleColumns 5 i = finalColumns i) ∧
    (middleColumns 0 = 11 ∧ middleColumns 1 = 14 ∧
      middleColumns 2 = 2 ∧ middleColumns 3 = 14) ∧
    (finalColumns 0 = 2 ∧ finalColumns 1 = 7 ∧
      finalColumns 2 = 7 ∧ finalColumns 3 = 7) ∧
    middleColumns 1 ≠ 5 := by
  have hs : ∀ i, i < 5 → columnSum seedDigits 5 i = seedColumns i :=
    fun i hi => (checked_seed i hi).2.1
  have hm : ∀ i, i < 5 → columnSum middleDigits 5 i = middleColumns i :=
    fun i hi => (checked_middle i hi).2
  have hf : ∀ i, i < 6 → columnSum finalDigits 6 i = finalColumns i :=
    fun i hi => (checked_final i hi).2.1
  have has : Admissible 5 seedColumns :=
    NormalizationBridge.admissible_congr 5 (columnSum seedDigits 5) seedColumns
      (NormalizationBridge.canonical_admissible 39082 seedDigits 5 canonical_seed) hs
  have ham : Admissible 5 middleColumns :=
    NormalizationBridge.admissible_congr 5 (columnSum middleDigits 5) middleColumns
      (NormalizationBridge.canonical_admissible 67175 middleDigits 5 canonical_middle) hm
  have haf : Admissible 6 finalColumns :=
    NormalizationBridge.admissible_congr 6 (columnSum finalDigits 6) finalColumns
      (NormalizationBridge.canonical_admissible 124351 finalDigits 6 canonical_final) hf
  exact ⟨by decide,
    numeric_steps.1,
    numeric_steps.2,
    canonical_seed,
    canonical_middle,
    canonical_final,
    hs,
    hm,
    hf,
    has,
    ham,
    haf,
    by decide,
    by decide,
    by decide,
    by decide,
    fun i hi => (checked_seed i hi).2.2.1,
    fun i hi => (checked_final i hi).2.2.1,
    fun i hi => (checked_seed i hi).2.2.2,
    fun i hi => (checked_final i hi).2.2.2,
    by decide,
    by decide,
    by decide⟩

#print axioms growing_two_seven_seven_seven_second_fourteen_control

end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenSecondFourteenControl
