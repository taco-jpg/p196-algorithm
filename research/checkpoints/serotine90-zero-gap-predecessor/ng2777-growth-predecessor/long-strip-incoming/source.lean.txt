import P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripControl

/-!
SOURCE_ONLY_NATIVE_PENDING.

One exact nongrowth incoming edge to the full47-column seedColumns profile.
The reached canonical digits and number differ from the prior control's seed.
The complete downstream42-field control is reused from the imported theorem.
This is a fixed local control, with no assertion of original196 orbit occurrence.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripIncomingControl

open DecimalDigits FoldedDecimal
open ZeroGapTwoSevenSevenSevenLongStripControl

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def parentDigits : Nat → Nat
  | 0 => 4
  | 1 => 9
  | 2 => 5
  | 3 => 7
  | 4 => 4
  | 5 => 9
  | 6 => 3
  | 7 => 2
  | 8 => 4
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 9
  | 18 => 9
  | 19 => 2
  | 20 => 9
  | 21 => 9
  | 22 => 9
  | 23 => 7
  | 24 => 2
  | 25 => 3
  | 26 => 2
  | 27 => 0
  | 28 => 2
  | 29 => 8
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
  | 41 => 3
  | 42 => 0
  | 43 => 0
  | 44 => 0
  | 45 => 8
  | 46 => 1
  | _ => 0

def parentColumns : Nat → Nat
  | 0 => 5
  | 1 => 17
  | 2 => 5
  | 3 => 7
  | 4 => 4
  | 5 => 12
  | 6 => 3
  | 7 => 2
  | 8 => 4
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 17
  | 18 => 11
  | 19 => 2
  | 20 => 11
  | 21 => 12
  | 22 => 11
  | 23 => 14
  | 24 => 11
  | 25 => 12
  | 26 => 11
  | 27 => 2
  | 28 => 11
  | 29 => 17
  | 30 => 9
  | 31 => 9
  | 32 => 9
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 9
  | 37 => 9
  | 38 => 4
  | 39 => 2
  | 40 => 3
  | 41 => 12
  | 42 => 4
  | 43 => 7
  | 44 => 5
  | 45 => 17
  | 46 => 5
  | _ => 0

def reachedDigits : Nat → Nat
  | 0 => 5
  | 1 => 7
  | 2 => 6
  | 3 => 7
  | 4 => 4
  | 5 => 2
  | 6 => 4
  | 7 => 2
  | 8 => 4
  | 9 => 9
  | 10 => 9
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 9
  | 15 => 9
  | 16 => 9
  | 17 => 7
  | 18 => 2
  | 19 => 3
  | 20 => 1
  | 21 => 3
  | 22 => 2
  | 23 => 5
  | 24 => 2
  | 25 => 3
  | 26 => 2
  | 27 => 3
  | 28 => 1
  | 29 => 8
  | 30 => 0
  | 31 => 0
  | 32 => 0
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 0
  | 37 => 0
  | 38 => 5
  | 39 => 2
  | 40 => 3
  | 41 => 2
  | 42 => 5
  | 43 => 7
  | 44 => 5
  | 45 => 7
  | 46 => 6
  | _ => 0

private theorem checked_parent (i : Nat) (hi : i < 47) :
    parentDigits i ≤ 9 ∧
    columnSum parentDigits 47 i = parentColumns i := by
  have ht : ((List.range 47).all fun i => decide (parentDigits i ≤ 9 ∧
    columnSum parentDigits 47 i = parentColumns i)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

private theorem checked_reached (i : Nat) (hi : i < 47) :
    reachedDigits i ≤ 9 ∧
    columnSum reachedDigits 47 i = seedColumns i ∧
    DecimalDigits.output parentColumns i = reachedDigits i ∧
    nextColumns parentColumns 47 i = seedColumns i := by
  have ht : ((List.range 47).all fun i => decide (reachedDigits i ≤ 9 ∧
    columnSum reachedDigits 47 i = seedColumns i ∧
    DecimalDigits.output parentColumns i = reachedDigits i ∧
    nextColumns parentColumns 47 i = seedColumns i)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

private theorem canonical_parent :
    Canonical 18000300000000000820232799929999999999423947594 parentDigits 47 := by
  exact ⟨by decide, fun i hi => (checked_parent i hi).1, by decide, by decide⟩

private theorem canonical_reached :
    Canonical 67575232500000000813232523132799999999424247675 reachedDigits 47 := by
  exact ⟨by decide, fun i hi => (checked_reached i hi).1, by decide, by decide⟩

private theorem numeric_edges :
    Lychrel196.step 18000300000000000820232799929999999999423947594 = 67575232500000000813232523132799999999424247675 ∧
    Lychrel196.step 67575232500000000813232523132799999999424247675 = 125249475000000000536365046364599999999947505251 := by
  constructor
  · have h := FoldedDecimal.step_eq_word_value 18000300000000000820232799929999999999423947594
      parentDigits parentColumns 47 canonical_parent
      (fun i hi => (checked_parent i hi).2)
    exact h.trans (by decide)
  · have h := FoldedDecimal.step_eq_word_value 67575232500000000813232523132799999999424247675
      reachedDigits seedColumns 47 canonical_reached
      (fun i hi => (checked_reached i hi).2.1)
    exact h.trans (by decide)

/-- A fixed nongrowth predecessor reaches the entire47-column control profile.
The reached number uses a different canonical digit split. All42 downstream
control fields are retained with that exact reached number, then11 incoming
facts are appended. No original196 orbit occurrence is asserted. -/
theorem physical_long_strip_one_incoming_control :
    0 < 67575232500000000813232523132799999999424247675 ∧
    Lychrel196.step 67575232500000000813232523132799999999424247675 = 125249475000000000536365046364599999999947505251 ∧
    Lychrel196.step 125249475000000000536365046364599999999947505251 = 277755224999999996000005609999600000000522447772 ∧
    Lychrel196.step 277755224999999996000005609999600000000522447772 = 555499450000000002999912110000299999999945005544 ∧
    Canonical 67575232500000000813232523132799999999424247675 reachedDigits 47 ∧
    Canonical 125249475000000000536365046364599999999947505251 middleDigits 48 ∧
    Canonical 277755224999999996000005609999600000000522447772 penultimateDigits 48 ∧
    Canonical 555499450000000002999912110000299999999945005544 finalDigits 48 ∧
    (∀ i, i < 47 → columnSum reachedDigits 47 i = seedColumns i) ∧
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
    11 ∣ 67575232500000000813232523132799999999424247675 ∧
    11 ∣ 125249475000000000536365046364599999999947505251 ∧
    11 ∣ 277755224999999996000005609999600000000522447772 ∧
    11 ∣ 555499450000000002999912110000299999999945005544 ∧
    67575232500000000813232523132799999999424247675 % 9 = 8 ∧
    125249475000000000536365046364599999999947505251 % 9 = 7 ∧
    277755224999999996000005609999600000000522447772 % 9 = 5 ∧
    555499450000000002999912110000299999999945005544 % 9 = 1 ∧
    0 < 18000300000000000820232799929999999999423947594 ∧
    Lychrel196.step 18000300000000000820232799929999999999423947594 = 67575232500000000813232523132799999999424247675 ∧
    Canonical 18000300000000000820232799929999999999423947594 parentDigits 47 ∧
    (∀ i, i < 47 → columnSum parentDigits 47 i = parentColumns i) ∧
    Admissible 47 parentColumns ∧
    DecimalDigits.carry parentColumns 47 = 0 ∧
    nextWidth parentColumns 47 = 47 ∧
    (∀ i, i < 47 → DecimalDigits.output parentColumns i = reachedDigits i) ∧
    (∀ i, i < 47 → nextColumns parentColumns 47 i = seedColumns i) ∧
    11 ∣ 18000300000000000820232799929999999999423947594 ∧
    18000300000000000820232799929999999999423947594 % 9 = 4 := by
  obtain ⟨
      h01, h02, h03, h04, h05, h06, h07,
      h08, h09, h10, h11, h12, h13, h14,
      h15, h16, h17, h18, h19, h20, h21,
      h22, h23, h24, h25, h26, h27, h28,
      h29, h30, h31, h32, h33, h34, h35,
      h36, h37, h38, h39, h40, h41, h42⟩ :=
    physical_long_strip_divisible_eleven_control
  have hreached : ∀ i, i < 47 → columnSum reachedDigits 47 i = seedColumns i :=
    fun i hi => (checked_reached i hi).2.1
  have hparent : ∀ i, i < 47 → columnSum parentDigits 47 i = parentColumns i :=
    fun i hi => (checked_parent i hi).2
  have haParent : Admissible 47 parentColumns :=
    NormalizationBridge.admissible_congr 47 (columnSum parentDigits 47) parentColumns
      (NormalizationBridge.canonical_admissible 18000300000000000820232799929999999999423947594
        parentDigits 47 canonical_parent) hparent
  exact ⟨by decide,
    numeric_edges.2,
    h03,
    h04,
    canonical_reached,
    h06,
    h07,
    h08,
    hreached,
    h10,
    h11,
    h12,
    h13,
    h14,
    h15,
    h16,
    h17,
    h18,
    h19,
    h20,
    h21,
    h22,
    h23,
    h24,
    h25,
    h26,
    h27,
    h28,
    h29,
    h30,
    h31,
    h32,
    h33,
    h34,
    by decide,
    h36,
    h37,
    h38,
    by decide,
    h40,
    h41,
    h42,
    by decide,
    numeric_edges.1,
    canonical_parent,
    hparent,
    haParent,
    by decide,
    by decide,
    fun i hi => (checked_reached i hi).2.2.1,
    fun i hi => (checked_reached i hi).2.2.2,
    by decide,
    by decide⟩

#print axioms physical_long_strip_one_incoming_control

end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenLongStripIncomingControl
