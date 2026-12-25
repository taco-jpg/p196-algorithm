import P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGapEightControl

/-!
SOURCE_ONLY_NATIVE_PENDING.
A complete extra nongrowing predecessor of the fixed gap-eight physical history.
The reached seed replaces only the earlier arbitrary digit realization.
All113 unchanged base fields are reused from the full119-field theorem.
Six seed fields are replaced; eleven actual parent fields are added.
No occurrence in the original196 orbit is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGapEightIncomingControl
open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGapEightControl
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 32000000

def parentDigits : Nat → Nat
  | 0 => 0
  | 1 => 3
  | 2 => 1
  | 3 => 7
  | 4 => 5
  | 5 => 0
  | 6 => 4
  | 7 => 2
  | 8 => 5
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 5
  | 15 => 7
  | 16 => 1
  | 17 => 0
  | 18 => 0
  | 19 => 1
  | 20 => 0
  | 21 => 0
  | 22 => 3
  | 23 => 6
  | 24 => 9
  | 25 => 2
  | 26 => 3
  | 27 => 9
  | 28 => 0
  | 29 => 1
  | 30 => 9
  | 31 => 9
  | 32 => 9
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 4
  | 37 => 4
  | 38 => 9
  | 39 => 9
  | 40 => 9
  | 41 => 1
  | 42 => 9
  | 43 => 9
  | 44 => 9
  | 45 => 9
  | 46 => 5
  | _ => 0

def parentColumns : Nat → Nat
  | 0 => 5
  | 1 => 12
  | 2 => 10
  | 3 => 16
  | 4 => 14
  | 5 => 1
  | 6 => 13
  | 7 => 11
  | 8 => 14
  | 9 => 4
  | 10 => 4
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 14
  | 15 => 16
  | 16 => 10
  | 17 => 1
  | 18 => 0
  | 19 => 10
  | 20 => 3
  | 21 => 2
  | 22 => 12
  | 23 => 12
  | 24 => 12
  | 25 => 2
  | 26 => 3
  | 27 => 10
  | 28 => 0
  | 29 => 1
  | 30 => 10
  | 31 => 16
  | 32 => 14
  | 33 => 9
  | 34 => 9
  | 35 => 9
  | 36 => 4
  | 37 => 4
  | 38 => 14
  | 39 => 11
  | 40 => 13
  | 41 => 1
  | 42 => 14
  | 43 => 16
  | 44 => 10
  | 45 => 12
  | 46 => 5
  | _ => 0

def reachedDigits : Nat → Nat
  | 0 => 5
  | 1 => 2
  | 2 => 1
  | 3 => 7
  | 4 => 5
  | 5 => 2
  | 6 => 3
  | 7 => 2
  | 8 => 5
  | 9 => 5
  | 10 => 4
  | 11 => 9
  | 12 => 9
  | 13 => 9
  | 14 => 4
  | 15 => 7
  | 16 => 1
  | 17 => 2
  | 18 => 0
  | 19 => 0
  | 20 => 4
  | 21 => 2
  | 22 => 2
  | 23 => 3
  | 24 => 3
  | 25 => 3
  | 26 => 3
  | 27 => 0
  | 28 => 1
  | 29 => 1
  | 30 => 0
  | 31 => 7
  | 32 => 5
  | 33 => 0
  | 34 => 0
  | 35 => 0
  | 36 => 5
  | 37 => 4
  | 38 => 4
  | 39 => 2
  | 40 => 4
  | 41 => 2
  | 42 => 4
  | 43 => 7
  | 44 => 1
  | 45 => 3
  | 46 => 6
  | _ => 0

private theorem checked_parent (i : Nat) (hi : i < 47) :
    parentDigits i ≤ 9 ∧ columnSum parentDigits 47 i = parentColumns i := by
  have ht : ((List.range 47).all fun i => decide
    (parentDigits i ≤ 9 ∧ columnSum parentDigits 47 i = parentColumns i)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

private theorem checked_reached (i : Nat) (hi : i < 47) :
    reachedDigits i ≤ 9 ∧ columnSum reachedDigits 47 i = qColumns i ∧
    DecimalDigits.output parentColumns i = reachedDigits i ∧
    nextColumns parentColumns 47 i = qColumns i := by
  have ht : ((List.range 47).all fun i => decide
    (reachedDigits i ≤ 9 ∧ columnSum reachedDigits 47 i = qColumns i ∧
     DecimalDigits.output parentColumns i = reachedDigits i ∧
     nextColumns parentColumns 47 i = qColumns i)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp ht) i (List.mem_range.mpr hi))

private theorem canonical_parent : Canonical 59999199944999999109329630010017500000524057130 parentDigits 47 := by
  exact ⟨by decide, fun i hi => (checked_parent i hi).1, by decide, by decide⟩

private theorem canonical_reached : Canonical 63174242445000570110333322400217499945523257125 reachedDigits 47 := by
  exact ⟨by decide, fun i hi => (checked_reached i hi).1, by decide, by decide⟩

private theorem admissible_parent : Admissible 47 parentColumns := by
  exact NormalizationBridge.admissible_congr 47
    (columnSum parentDigits 47) parentColumns
    (NormalizationBridge.canonical_admissible 59999199944999999109329630010017500000524057130 parentDigits 47 canonical_parent)
    (fun i hi => (checked_parent i hi).2)

private theorem numeric_parent : Lychrel196.step 59999199944999999109329630010017500000524057130 = 63174242445000570110333322400217499945523257125 := by
  have h := FoldedDecimal.step_eq_word_value 59999199944999999109329630010017500000524057130
    parentDigits parentColumns 47 canonical_parent (fun i hi => (checked_parent i hi).2)
  exact h.trans (by decide)

private theorem numeric_reached
    (hc : Canonical 95299474999999991310755300000005000000000005002 qDigits 47)
    (hcols : ∀ i, i < 47 → columnSum qDigits 47 i = qColumns i)
    (hstep : Lychrel196.step 95299474999999991310755300000005000000000005002 = 115349475000000041310755655701324999999947504261) :
    Lychrel196.step 63174242445000570110333322400217499945523257125 = 115349475000000041310755655701324999999947504261 := by
  have hold := FoldedDecimal.step_eq_word_value 95299474999999991310755300000005000000000005002
    qDigits qColumns 47 hc hcols
  have hnew := FoldedDecimal.step_eq_word_value 63174242445000570110333322400217499945523257125
    reachedDigits qColumns 47 canonical_reached (fun i hi => (checked_reached i hi).2.1)
  exact hnew.trans (hold.symm.trans hstep)

theorem physical_f8_exit10_gap_eight_one_incoming_control :
    0 < 63174242445000570110333322400217499945523257125 ∧
    Lychrel196.step 63174242445000570110333322400217499945523257125 = 115349475000000041310755655701324999999947504261 ∧
    Lychrel196.step 115349475000000041310755655701324999999947504261 = 277755224999999464418312212714465000000522447772 ∧
    Lychrel196.step 277755224999999464418312212714465000000522447772 = 555499450000000028835524426528929999999945005544 ∧
    Lychrel196.step 555499450000000028835524426528929999999945005544 = 1000999999999999958661148852067750000000000000099 ∧
    Lychrel196.step 1000999999999999958661148852067750000000000000099 = 10901000000000000536263737263736349999999999990100 ∧
    Lychrel196.step 10901000000000000536263737263736349999999999990100 = 11010999999999994900000010999999850000000000001001 ∧
    Lychrel196.step 11010999999999994900000010999999850000000000001001 = 21021000000000000799999912000000799999999999902012 ∧
    Lychrel196.step 21021000000000000799999912000000799999999999902012 = 42042000000000000499999934000000499999999999914024 ∧
    Lychrel196.step 42042000000000000499999934000000499999999999914024 = 84083999999999999899999977999999899999999999938048 ∧
    Canonical 63174242445000570110333322400217499945523257125 reachedDigits 47 ∧
    Canonical 115349475000000041310755655701324999999947504261 rDigits 48 ∧
    Canonical 277755224999999464418312212714465000000522447772 pDigits 48 ∧
    Canonical 555499450000000028835524426528929999999945005544 targetDigits 48 ∧
    Canonical 1000999999999999958661148852067750000000000000099 growthDigits 49 ∧
    Canonical 10901000000000000536263737263736349999999999990100 eDigits 50 ∧
    Canonical 11010999999999994900000010999999850000000000001001 hDigits 50 ∧
    Canonical 21021000000000000799999912000000799999999999902012 kDigits 50 ∧
    Canonical 42042000000000000499999934000000499999999999914024 mDigits 50 ∧
    Canonical 84083999999999999899999977999999899999999999938048 outputDigits 50 ∧
    (∀ i, i < 47 → columnSum reachedDigits 47 i = qColumns i) ∧
    (∀ i, i < 48 → columnSum rDigits 48 i = rColumns i) ∧
    (∀ i, i < 48 → columnSum pDigits 48 i = pColumns i) ∧
    (∀ i, i < 48 → columnSum targetDigits 48 i = targetColumns i) ∧
    (∀ i, i < 49 → columnSum growthDigits 49 i = growthColumns i) ∧
    (∀ i, i < 50 → columnSum eDigits 50 i = eColumns i) ∧
    (∀ i, i < 50 → columnSum hDigits 50 i = hColumns i) ∧
    (∀ i, i < 50 → columnSum kDigits 50 i = kColumns i) ∧
    (∀ i, i < 50 → columnSum mDigits 50 i = mColumns i) ∧
    Admissible 47 qColumns ∧
    Admissible 48 rColumns ∧
    Admissible 48 pColumns ∧
    Admissible 48 targetColumns ∧
    Admissible 49 growthColumns ∧
    Admissible 50 eColumns ∧
    Admissible 50 hColumns ∧
    Admissible 50 kColumns ∧
    Admissible 50 mColumns ∧
    DecimalDigits.carry qColumns 47 = 1 ∧
    DecimalDigits.carry rColumns 48 = 0 ∧
    DecimalDigits.carry pColumns 48 = 0 ∧
    DecimalDigits.carry targetColumns 48 = 1 ∧
    DecimalDigits.carry growthColumns 49 = 1 ∧
    DecimalDigits.carry eColumns 50 = 0 ∧
    DecimalDigits.carry hColumns 50 = 0 ∧
    DecimalDigits.carry kColumns 50 = 0 ∧
    nextWidth qColumns 47 = 48 ∧
    nextWidth rColumns 48 = 48 ∧
    nextWidth pColumns 48 = 48 ∧
    nextWidth targetColumns 48 = 49 ∧
    nextWidth growthColumns 49 = 50 ∧
    nextWidth eColumns 50 = 50 ∧
    nextWidth hColumns 50 = 50 ∧
    nextWidth kColumns 50 = 50 ∧
    (∀ i, i < 48 → DecimalDigits.extended qColumns 47 i = rDigits i) ∧
    (∀ i, i < 48 → nextColumns qColumns 47 i = rColumns i) ∧
    (∀ i, i < 48 → DecimalDigits.output rColumns i = pDigits i) ∧
    (∀ i, i < 48 → nextColumns rColumns 48 i = pColumns i) ∧
    (∀ i, i < 48 → DecimalDigits.output pColumns i = targetDigits i) ∧
    (∀ i, i < 48 → nextColumns pColumns 48 i = targetColumns i) ∧
    (∀ i, i < 49 → DecimalDigits.extended targetColumns 48 i = growthDigits i) ∧
    (∀ i, i < 49 → nextColumns targetColumns 48 i = growthColumns i) ∧
    (∀ i, i < 50 → DecimalDigits.extended growthColumns 49 i = eDigits i) ∧
    (∀ i, i < 50 → nextColumns growthColumns 49 i = eColumns i) ∧
    (∀ i, i < 50 → DecimalDigits.output eColumns i = hDigits i) ∧
    (∀ i, i < 50 → nextColumns eColumns 50 i = hColumns i) ∧
    (∀ i, i < 50 → DecimalDigits.output hColumns i = kDigits i) ∧
    (∀ i, i < 50 → nextColumns hColumns 50 i = kColumns i) ∧
    (∀ i, i < 50 → DecimalDigits.output kColumns i = mDigits i) ∧
    (∀ i, i < 50 → nextColumns kColumns 50 i = mColumns i) ∧
    (∀ i, i < 50 → DecimalDigits.output mColumns i = outputDigits i) ∧
    (rColumns 0 = 2 ∧ rColumns 1 = 7 ∧ rColumns 2 = 7 ∧ rColumns 3 = 7 ∧
      DecimalDigits.carry rColumns 1 = 0 ∧ DecimalDigits.carry rColumns 2 = 0 ∧
      DecimalDigits.carry rColumns 3 = 0 ∧ DecimalDigits.carry rColumns 4 = 0 ∧
      DecimalDigits.carry rColumns 47 = 0 ∧ DecimalDigits.carry rColumns 46 = 0 ∧
      DecimalDigits.carry rColumns 45 = 0 ∧ DecimalDigits.carry rColumns 44 = 0) ∧
    (DecimalDigits.carry pColumns 4 = 1 ∧ DecimalDigits.carry pColumns 44 = 0) ∧
    (qColumns 3 = 14 ∧ qColumns 4 = 9 ∧ rColumns 4 = 4 ∧ pColumns 4 = 9 ∧
      DecimalDigits.carry qColumns 4 = 1 ∧ DecimalDigits.carry qColumns 5 = 1 ∧
      DecimalDigits.carry qColumns 44 = 1 ∧ DecimalDigits.carry qColumns 43 = 0 ∧
      DecimalDigits.carry qColumns 42 = 0 ∧ DecimalDigits.carry rColumns 5 = 0 ∧
      DecimalDigits.carry rColumns 43 = 1 ∧ DecimalDigits.carry pColumns 5 = 1 ∧
      DecimalDigits.carry pColumns 43 = 0) ∧
    ((6 : Nat) ≤ 16 ∧ (16 : Nat) < 48-4 ∧ (24 : Nat) = 16+8 ∧ (48 : Nat) = 2*24) ∧
    (targetColumns 0 = 9 ∧ targetColumns 1 = 9 ∧ targetColumns 2 = 10) ∧
    (∀ i, 3 ≤ i → i < 16 → targetColumns i = 9) ∧
    targetColumns 16 = 4 ∧
    (targetColumns 17 = 17 ∧ targetColumns 18 = 16 ∧ targetColumns 19 = 5 ∧
      targetColumns 20 = 10 ∧ targetColumns 21 = 11 ∧ targetColumns 22 = 4 ∧
      targetColumns 23 = 8 ∧ targetColumns 24 = 8) ∧
    (DecimalDigits.carry targetColumns 18 = 1 ∧ DecimalDigits.carry targetColumns 19 = 1 ∧
      DecimalDigits.carry targetColumns 30 = 1 ∧ growthColumns 17 = 12 ∧ growthColumns 18 = 15 ∧
      DecimalDigits.carry growthColumns 19 = 1 ∧ DecimalDigits.carry growthColumns 31 = 1) ∧
    eColumns 17 = 8 ∧
    eColumns 18 = 9 ∧
    (∀ i, 18 ≤ i → i < 24 → eColumns i = 9) ∧
    eColumns 24 = 10 ∧
    (growthColumns 24 = 16 ∧ hColumns 24 = 1 ∧ kColumns 24 = 3 ∧ mColumns 24 = 7 ∧
      DecimalDigits.carry hColumns 26 = 0 ∧ DecimalDigits.carry targetColumns 24 = 0 ∧
      DecimalDigits.carry targetColumns 25 = 0) ∧
    (∀ i, i < 50 → mColumns i ≤ 9) ∧
    (qColumns 15 = 14 ∧ DecimalDigits.carry qColumns 16 = 1 ∧
      DecimalDigits.carry qColumns 31 = 0 ∧ DecimalDigits.carry rColumns 16 = 0 ∧
      DecimalDigits.carry rColumns 32 = 0 ∧ DecimalDigits.carry pColumns 16 = 0 ∧
      DecimalDigits.carry pColumns 32 = 1) ∧
    11 ∣ 63174242445000570110333322400217499945523257125 ∧
    11 ∣ 115349475000000041310755655701324999999947504261 ∧
    11 ∣ 277755224999999464418312212714465000000522447772 ∧
    11 ∣ 555499450000000028835524426528929999999945005544 ∧
    11 ∣ 1000999999999999958661148852067750000000000000099 ∧
    11 ∣ 10901000000000000536263737263736349999999999990100 ∧
    11 ∣ 11010999999999994900000010999999850000000000001001 ∧
    11 ∣ 21021000000000000799999912000000799999999999902012 ∧
    11 ∣ 42042000000000000499999934000000499999999999914024 ∧
    11 ∣ 84083999999999999899999977999999899999999999938048 ∧
    11 ∣ value qColumns 47 ∧
    11 ∣ value rColumns 48 ∧
    11 ∣ value pColumns 48 ∧
    11 ∣ value targetColumns 48 ∧
    11 ∣ value growthColumns 49 ∧
    11 ∣ value eColumns 50 ∧
    11 ∣ value hColumns 50 ∧
    11 ∣ value kColumns 50 ∧
    11 ∣ value mColumns 50 ∧
    63174242445000570110333322400217499945523257125 % 9 = 5 ∧
    115349475000000041310755655701324999999947504261 % 9 = 1 ∧
    277755224999999464418312212714465000000522447772 % 9 = 2 ∧
    555499450000000028835524426528929999999945005544 % 9 = 4 ∧
    1000999999999999958661148852067750000000000000099 % 9 = 8 ∧
    10901000000000000536263737263736349999999999990100 % 9 = 7 ∧
    11010999999999994900000010999999850000000000001001 % 9 = 5 ∧
    21021000000000000799999912000000799999999999902012 % 9 = 1 ∧
    42042000000000000499999934000000499999999999914024 % 9 = 2 ∧
    84083999999999999899999977999999899999999999938048 % 9 = 4 ∧
    value targetColumns 48 % 9 = 8 ∧
    value growthColumns 49 % 9 = 7 ∧
    ¬ 3 ∣ value targetColumns 48 ∧
    0 < 59999199944999999109329630010017500000524057130 ∧
    Lychrel196.step 59999199944999999109329630010017500000524057130 = 63174242445000570110333322400217499945523257125 ∧
    Canonical 59999199944999999109329630010017500000524057130 parentDigits 47 ∧
    (∀ i, i < 47 → columnSum parentDigits 47 i = parentColumns i) ∧
    Admissible 47 parentColumns ∧
    DecimalDigits.carry parentColumns 47 = 0 ∧
    nextWidth parentColumns 47 = 47 ∧
    (∀ i, i < 47 → DecimalDigits.output parentColumns i = reachedDigits i) ∧
    (∀ i, i < 47 → nextColumns parentColumns 47 i = qColumns i) ∧
    11 ∣ 59999199944999999109329630010017500000524057130 ∧
    59999199944999999109329630010017500000524057130 % 9 = 7 := by
  rcases physical_f8_exit10_gap_eight_control with
    ⟨h001, h002, h003, h004, h005, h006, h007, h008, h009, h010, h011, h012, h013, h014, h015, h016, h017, h018, h019, h020, h021, h022, h023, h024, h025, h026, h027, h028, h029, h030, h031, h032, h033, h034, h035, h036, h037, h038, h039, h040, h041, h042, h043, h044, h045, h046, h047, h048, h049, h050, h051, h052, h053, h054, h055, h056, h057, h058, h059, h060, h061, h062, h063, h064, h065, h066, h067, h068, h069, h070, h071, h072, h073, h074, h075, h076, h077, h078, h079, h080, h081, h082, h083, h084, h085, h086, h087, h088, h089, h090, h091, h092, h093, h094, h095, h096, h097, h098, h099, h100, h101, h102, h103, h104, h105, h106, h107, h108, h109, h110, h111, h112, h113, h114, h115, h116, h117, h118, h119⟩
  exact ⟨by decide,
    numeric_reached h011 h021 h002,
    h003,
    h004,
    h005,
    h006,
    h007,
    h008,
    h009,
    h010,
    canonical_reached,
    h012,
    h013,
    h014,
    h015,
    h016,
    h017,
    h018,
    h019,
    h020,
    fun i hi => (checked_reached i hi).2.1,
    h022,
    h023,
    h024,
    h025,
    h026,
    h027,
    h028,
    h029,
    h030,
    h031,
    h032,
    h033,
    h034,
    h035,
    h036,
    h037,
    h038,
    h039,
    h040,
    h041,
    h042,
    h043,
    h044,
    h045,
    h046,
    h047,
    h048,
    h049,
    h050,
    h051,
    h052,
    h053,
    h054,
    h055,
    h056,
    h057,
    h058,
    h059,
    h060,
    h061,
    h062,
    h063,
    h064,
    h065,
    h066,
    h067,
    h068,
    h069,
    h070,
    h071,
    h072,
    h073,
    h074,
    h075,
    h076,
    h077,
    h078,
    h079,
    h080,
    h081,
    h082,
    h083,
    h084,
    h085,
    h086,
    h087,
    by decide,
    h089,
    h090,
    h091,
    h092,
    h093,
    h094,
    h095,
    h096,
    h097,
    h098,
    h099,
    h100,
    h101,
    h102,
    h103,
    h104,
    h105,
    h106,
    by decide,
    h108,
    h109,
    h110,
    h111,
    h112,
    h113,
    h114,
    h115,
    h116,
    h117,
    h118,
    h119,
    by decide,
    numeric_parent,
    canonical_parent,
    fun i hi => (checked_parent i hi).2,
    admissible_parent,
    by decide,
    by decide,
    fun i hi => (checked_reached i hi).2.2.1,
    fun i hi => (checked_reached i hi).2.2.2,
    by decide,
    by decide⟩

#print axioms physical_f8_exit10_gap_eight_one_incoming_control
end P196.Actual196NongrowthAdjacency.ZeroGapTwoSevenSevenSevenGapEightIncomingControl
