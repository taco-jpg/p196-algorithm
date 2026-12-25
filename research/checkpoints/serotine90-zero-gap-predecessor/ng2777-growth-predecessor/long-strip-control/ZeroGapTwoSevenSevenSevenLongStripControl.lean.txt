import P196.Foundations.LychrelDigitSums

/-! An explicit complete47/48-column local control. No orbit196 occurrence is asserted. -/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def seedDigits : Nat → Nat
  | 0 => 9
  | 1 => 9
  | 2 => 9
  | 3 => 9
  | 4 => 9
  | 5 => 4
  | 6 => 7
  | 7 => 4
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 9
  | 18 => 3
  | 19 => 6
  | 20 => 3
  | 21 => 6
  | 22 => 4
  | 23 => 5
  | 24 => 0
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | 29 => 6
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 0
  | 40 => 0
  | 41 => 0
  | 42 => 0
  | 43 => 5
  | 44 => 2
  | 45 => 5
  | 46 => 2
  | _ => 0

def seedColumns : Nat → Nat
  | 0 => 11
  | 1 => 14
  | 2 => 11
  | 3 => 14
  | 4 => 9
  | 5 => 4
  | 6 => 7
  | 7 => 4
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 15
  | 18 => 3
  | 19 => 6
  | 20 => 3
  | 21 => 6
  | 22 => 4
  | 23 => 10
  | 24 => 4
  | 25 => 6
  | 26 => 3
  | 27 => 6
  | 28 => 3
  | 29 => 15
  | 30 => 9
  | 31 => 9
  | 32 => 9
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 4
  | 40 => 7
  | 41 => 4
  | 42 => 9
  | 43 => 14
  | 44 => 11
  | 45 => 14
  | 46 => 11
  | _ => 0

def middleDigits : Nat → Nat
  | 0 => 1
  | 1 => 5
  | 2 => 2
  | 3 => 5
  | 4 => 0
  | 5 => 5
  | 6 => 7
  | 7 => 4
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 5
  | 18 => 4
  | 19 => 6
  | 20 => 3
  | 21 => 6
  | 22 => 4
  | 23 => 0
  | 24 => 5
  | 25 => 6
  | 26 => 3
  | 27 => 6
  | 28 => 3
  | 29 => 5
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 5
  | 40 => 7
  | 41 => 4
  | 42 => 9
  | 43 => 4
  | 44 => 2
  | 45 => 5
  | 46 => 2
  | 47 => 1
  | _ => 0

def middleColumns : Nat → Nat
  | 0 => 2
  | 1 => 7
  | 2 => 7
  | 3 => 7
  | 4 => 4
  | 5 => 14
  | 6 => 11
  | 7 => 11
  | 8 => 14
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 5
  | 18 => 9
  | 19 => 9
  | 20 => 9
  | 21 => 9
  | 22 => 10
  | 23 => 5
  | 24 => 5
  | 25 => 10
  | 26 => 9
  | 27 => 9
  | 28 => 9
  | 29 => 9
  | 30 => 5
  | 31 => 9
  | 32 => 9
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 14
  | 40 => 11
  | 41 => 11
  | 42 => 14
  | 43 => 4
  | 44 => 7
  | 45 => 7
  | 46 => 7
  | 47 => 2
  | _ => 0

def penultimateDigits : Nat → Nat
  | 0 => 2
  | 1 => 7
  | 2 => 7
  | 3 => 7
  | 4 => 4
  | 5 => 4
  | 6 => 2
  | 7 => 2
  | 8 => 5
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | 15 => 0
  | 16 => 0
  | 17 => 6
  | 18 => 9
  | 19 => 9
  | 20 => 9
  | 21 => 9
  | 22 => 0
  | 23 => 6
  | 24 => 5
  | 25 => 0
  | 26 => 0
  | 27 => 0
  | 28 => 0
  | 29 => 0
  | 30 => 6
  | 31 => 9
  | 32 => 9
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 4
  | 40 => 2
  | 41 => 2
  | 42 => 5
  | 43 => 5
  | 44 => 7
  | 45 => 7
  | 46 => 7
  | 47 => 2
  | _ => 0

def penultimateColumns : Nat → Nat
  | 0 => 4
  | 1 => 14
  | 2 => 14
  | 3 => 14
  | 4 => 9
  | 5 => 9
  | 6 => 4
  | 7 => 4
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 12
  | 18 => 9
  | 19 => 9
  | 20 => 9
  | 21 => 9
  | 22 => 0
  | 23 => 11
  | 24 => 11
  | 25 => 0
  | 26 => 9
  | 27 => 9
  | 28 => 9
  | 29 => 9
  | 30 => 12
  | 31 => 9
  | 32 => 9
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 9
  | 40 => 4
  | 41 => 4
  | 42 => 9
  | 43 => 9
  | 44 => 14
  | 45 => 14
  | 46 => 14
  | 47 => 4
  | _ => 0

def finalDigits : Nat → Nat
  | 0 => 4
  | 1 => 4
  | 2 => 5
  | 3 => 5
  | 4 => 0
  | 5 => 0
  | 6 => 5
  | 7 => 4
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 2
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | 21 => 0
  | 22 => 1
  | 23 => 1
  | 24 => 2
  | 25 => 1
  | 26 => 9
  | 27 => 9
  | 28 => 9
  | 29 => 9
  | 30 => 2
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 0
  | 39 => 0
  | 40 => 5
  | 41 => 4
  | 42 => 9
  | 43 => 9
  | 44 => 4
  | 45 => 5
  | 46 => 5
  | 47 => 5
  | _ => 0

def finalColumns : Nat → Nat
  | 0 => 9
  | 1 => 9
  | 2 => 10
  | 3 => 9
  | 4 => 9
  | 5 => 9
  | 6 => 9
  | 7 => 9
  | 8 => 9
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 4
  | 18 => 9
  | 19 => 9
  | 20 => 9
  | 21 => 9
  | 22 => 2
  | 23 => 3
  | 24 => 3
  | 25 => 2
  | 26 => 9
  | 27 => 9
  | 28 => 9
  | 29 => 9
  | 30 => 4
  | 31 => 9
  | 32 => 9
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 9
  | 39 => 9
  | 40 => 9
  | 41 => 9
  | 42 => 9
  | 43 => 9
  | 44 => 9
  | 45 => 10
  | 46 => 9
  | 47 => 9
  | _ => 0

private theorem checked_seed (i : Nat) (hi : i < 47) :
    seedDigits i ≤ 9 ∧
    columnSum seedDigits 47 i = seedColumns i := by
  have ht : ((List.range 47).all fun i => decide (seedDigits i ≤ 9 ∧
    columnSum seedDigits 47 i = seedColumns i)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

private theorem checked_middle (i : Nat) (hi : i < 48) :
    middleDigits i ≤ 9 ∧
    columnSum middleDigits 48 i = middleColumns i
    ∧ DecimalDigits.extended seedColumns 47 i = middleDigits i
    ∧ nextColumns seedColumns 47 i = middleColumns i := by
  have ht : ((List.range 48).all fun i => decide (middleDigits i ≤ 9 ∧
    columnSum middleDigits 48 i = middleColumns i
    ∧ DecimalDigits.extended seedColumns 47 i = middleDigits i
    ∧ nextColumns seedColumns 47 i = middleColumns i)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

private theorem checked_penultimate (i : Nat) (hi : i < 48) :
    penultimateDigits i ≤ 9 ∧
    columnSum penultimateDigits 48 i = penultimateColumns i
    ∧ DecimalDigits.output middleColumns i = penultimateDigits i
    ∧ nextColumns middleColumns 48 i = penultimateColumns i := by
  have ht : ((List.range 48).all fun i => decide (penultimateDigits i ≤ 9 ∧
    columnSum penultimateDigits 48 i = penultimateColumns i
    ∧ DecimalDigits.output middleColumns i = penultimateDigits i
    ∧ nextColumns middleColumns 48 i = penultimateColumns i)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

private theorem checked_final (i : Nat) (hi : i < 48) :
    finalDigits i ≤ 9 ∧
    columnSum finalDigits 48 i = finalColumns i
    ∧ DecimalDigits.output penultimateColumns i = finalDigits i
    ∧ nextColumns penultimateColumns 48 i = finalColumns i := by
  have ht : ((List.range 48).all fun i => decide (finalDigits i ≤ 9 ∧
    columnSum finalDigits 48 i = finalColumns i
    ∧ DecimalDigits.output penultimateColumns i = finalDigits i
    ∧ nextColumns penultimateColumns 48 i = finalColumns i)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

private theorem canonical_seed : Canonical 25250000000000000600000546363999999999947499999 seedDigits 47 := by
  exact ⟨by decide, fun i hi => (checked_seed i hi).1, by decide, by decide⟩

private theorem canonical_middle : Canonical 125249475000000000536365046364599999999947505251 middleDigits 48 := by
  exact ⟨by decide, fun i hi => (checked_middle i hi).1, by decide, by decide⟩

private theorem canonical_penultimate : Canonical 277755224999999996000005609999600000000522447772 penultimateDigits 48 := by
  exact ⟨by decide, fun i hi => (checked_penultimate i hi).1, by decide, by decide⟩

private theorem canonical_final : Canonical 555499450000000002999912110000299999999945005544 finalDigits 48 := by
  exact ⟨by decide, fun i hi => (checked_final i hi).1, by decide, by decide⟩

private theorem numeric_steps :
    Lychrel196.step 25250000000000000600000546363999999999947499999 = 125249475000000000536365046364599999999947505251 ∧
    Lychrel196.step 125249475000000000536365046364599999999947505251 = 277755224999999996000005609999600000000522447772 ∧
    Lychrel196.step 277755224999999996000005609999600000000522447772 = 555499450000000002999912110000299999999945005544 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := FoldedDecimal.step_eq_word_value 25250000000000000600000546363999999999947499999
      seedDigits seedColumns 47 canonical_seed
      (fun i hi => (checked_seed i hi).2)
    exact h.trans (by decide)
  · have h := FoldedDecimal.step_eq_word_value 125249475000000000536365046364599999999947505251
      middleDigits middleColumns 48 canonical_middle
      (fun i hi => (checked_middle i hi).2.1)
    exact h.trans (by decide)
  · have h := FoldedDecimal.step_eq_word_value 277755224999999996000005609999600000000522447772
      penultimateDigits penultimateColumns 48 canonical_penultimate
      (fun i hi => (checked_penultimate i hi).2.1)
    exact h.trans (by decide)

private theorem checked_nine_strip (i : Nat) (hi0 : 3 ≤ i) (hi : i < 17) :
    finalColumns i = 9 := by
  have ht : ((List.range 17).all fun i => decide (3 ≤ i → finalColumns i = 9)) = true := by decide
  exact (of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))) hi0

/-- A complete canonical control for the long local strip, including all full-width
physical joins, three numeric steps, the actual marker, and divisibility by11.
This theorem has no hypothesis or assertion of occurrence in the orbit of196. -/
theorem physical_long_strip_divisible_eleven_control :
    0 < 25250000000000000600000546363999999999947499999 ∧
    Lychrel196.step 25250000000000000600000546363999999999947499999 = 125249475000000000536365046364599999999947505251 ∧
    Lychrel196.step 125249475000000000536365046364599999999947505251 = 277755224999999996000005609999600000000522447772 ∧
    Lychrel196.step 277755224999999996000005609999600000000522447772 = 555499450000000002999912110000299999999945005544 ∧
    Canonical 25250000000000000600000546363999999999947499999 seedDigits 47 ∧
    Canonical 125249475000000000536365046364599999999947505251 middleDigits 48 ∧
    Canonical 277755224999999996000005609999600000000522447772 penultimateDigits 48 ∧
    Canonical 555499450000000002999912110000299999999945005544 finalDigits 48 ∧
    (∀ i, i < 47 → columnSum seedDigits 47 i = seedColumns i) ∧
    (∀ i, i < 48 → columnSum middleDigits 48 i = middleColumns i) ∧
    (∀ i, i < 48 → columnSum penultimateDigits 48 i = penultimateColumns i) ∧
    (∀ i, i < 48 → columnSum finalDigits 48 i = finalColumns i) ∧
    Admissible 47 seedColumns ∧
    Admissible 48 middleColumns ∧
    Admissible 48 penultimateColumns ∧
    Admissible 48 finalColumns ∧
    DecimalDigits.carry seedColumns 47 = 1 ∧
    DecimalDigits.carry middleColumns 48 = 0 ∧
    DecimalDigits.carry penultimateColumns 48 = 0 ∧
    nextWidth seedColumns 47 = 48 ∧
    nextWidth middleColumns 48 = 48 ∧
    nextWidth penultimateColumns 48 = 48 ∧
    (∀ i, i < 48 → DecimalDigits.extended seedColumns 47 i = middleDigits i) ∧
    (∀ i, i < 48 → nextColumns seedColumns 47 i = middleColumns i) ∧
    (∀ i, i < 48 → DecimalDigits.output middleColumns i = penultimateDigits i) ∧
    (∀ i, i < 48 → nextColumns middleColumns 48 i = penultimateColumns i) ∧
    (∀ i, i < 48 → DecimalDigits.output penultimateColumns i = finalDigits i) ∧
    (∀ i, i < 48 → nextColumns penultimateColumns 48 i = finalColumns i) ∧
    (middleColumns 0 = 2 ∧ middleColumns 1 = 7 ∧ middleColumns 2 = 7 ∧ middleColumns 3 = 7 ∧
      DecimalDigits.carry middleColumns 1 = 0 ∧ DecimalDigits.carry middleColumns 2 = 0 ∧
      DecimalDigits.carry middleColumns 3 = 0 ∧ DecimalDigits.carry middleColumns 4 = 0 ∧
      DecimalDigits.carry middleColumns 47 = 0 ∧ DecimalDigits.carry middleColumns 46 = 0 ∧
      DecimalDigits.carry middleColumns 45 = 0 ∧ DecimalDigits.carry middleColumns 44 = 0) ∧
    (DecimalDigits.carry penultimateColumns 4 = 1 ∧ DecimalDigits.carry penultimateColumns 44 = 0) ∧
    (seedColumns 3 = 14 ∧ seedColumns 4 = 9 ∧ middleColumns 4 = 4 ∧ penultimateColumns 4 = 9 ∧
      DecimalDigits.carry seedColumns 4 = 1 ∧ DecimalDigits.carry seedColumns 5 = 1 ∧
      DecimalDigits.carry seedColumns 44 = 1 ∧ DecimalDigits.carry seedColumns 43 = 0 ∧
      DecimalDigits.carry seedColumns 42 = 0 ∧ DecimalDigits.carry middleColumns 5 = 0 ∧
      DecimalDigits.carry middleColumns 43 = 1 ∧ DecimalDigits.carry penultimateColumns 5 = 1 ∧
      DecimalDigits.carry penultimateColumns 43 = 0) ∧
    (finalColumns 0 = 9 ∧ finalColumns 1 = 9 ∧ finalColumns 2 = 10) ∧
    (∀ i, 3 ≤ i → i < 17 → finalColumns i = 9) ∧
    finalColumns 17 = 4 ∧
    11 ∣ 25250000000000000600000546363999999999947499999 ∧
    11 ∣ 125249475000000000536365046364599999999947505251 ∧
    11 ∣ 277755224999999996000005609999600000000522447772 ∧
    11 ∣ 555499450000000002999912110000299999999945005544 ∧
    25250000000000000600000546363999999999947499999 % 9 = 8 ∧
    125249475000000000536365046364599999999947505251 % 9 = 7 ∧
    277755224999999996000005609999600000000522447772 % 9 = 5 ∧
    555499450000000002999912110000299999999945005544 % 9 = 1 := by
  have h0 : ∀ i, i < 47 → columnSum seedDigits 47 i = seedColumns i :=
    fun i hi => (checked_seed i hi).2
  have ha0 : Admissible 47 seedColumns :=
    NormalizationBridge.admissible_congr 47 (columnSum seedDigits 47) seedColumns
      (NormalizationBridge.canonical_admissible 25250000000000000600000546363999999999947499999 seedDigits 47 canonical_seed) h0
  have h1 : ∀ i, i < 48 → columnSum middleDigits 48 i = middleColumns i :=
    fun i hi => (checked_middle i hi).2.1
  have ha1 : Admissible 48 middleColumns :=
    NormalizationBridge.admissible_congr 48 (columnSum middleDigits 48) middleColumns
      (NormalizationBridge.canonical_admissible 125249475000000000536365046364599999999947505251 middleDigits 48 canonical_middle) h1
  have h2 : ∀ i, i < 48 → columnSum penultimateDigits 48 i = penultimateColumns i :=
    fun i hi => (checked_penultimate i hi).2.1
  have ha2 : Admissible 48 penultimateColumns :=
    NormalizationBridge.admissible_congr 48 (columnSum penultimateDigits 48) penultimateColumns
      (NormalizationBridge.canonical_admissible 277755224999999996000005609999600000000522447772 penultimateDigits 48 canonical_penultimate) h2
  have h3 : ∀ i, i < 48 → columnSum finalDigits 48 i = finalColumns i :=
    fun i hi => (checked_final i hi).2.1
  have ha3 : Admissible 48 finalColumns :=
    NormalizationBridge.admissible_congr 48 (columnSum finalDigits 48) finalColumns
      (NormalizationBridge.canonical_admissible 555499450000000002999912110000299999999945005544 finalDigits 48 canonical_final) h3
  exact ⟨by decide,
    numeric_steps.1,
    numeric_steps.2.1,
    numeric_steps.2.2,
    canonical_seed,
    canonical_middle,
    canonical_penultimate,
    canonical_final,
    h0,
    h1,
    h2,
    h3,
    ha0,
    ha1,
    ha2,
    ha3,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    fun i hi => (checked_middle i hi).2.2.1,
    fun i hi => (checked_middle i hi).2.2.2,
    fun i hi => (checked_penultimate i hi).2.2.1,
    fun i hi => (checked_penultimate i hi).2.2.2,
    fun i hi => (checked_final i hi).2.2.1,
    fun i hi => (checked_final i hi).2.2.2,
    by decide,
    by decide,
    by decide,
    by decide,
    checked_nine_strip,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide⟩

#print axioms physical_long_strip_divisible_eleven_control
end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl
