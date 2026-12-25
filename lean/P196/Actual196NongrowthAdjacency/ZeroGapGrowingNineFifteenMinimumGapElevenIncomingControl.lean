import P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineFifteenMinimumGapElevenControl

/-!
SOURCE_ONLY_NATIVE_PENDING.
One additional actual nongrowing edge into the SAME complete oldest pair row
of the49-field control. Its reached canonical numeral differs from the old
chosen seed, and merges exactly at controlNumber1. No additional earlier
edge or actual196 membership is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineFifteenMinimumGapElevenIncomingControl

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineFifteenMinimumGapElevenControl

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option synthInstance.maxSize 8192

def incomingRow (i : Nat) : Nat :=
  (#[3, 6, 7, 3, 4, 14, 15, 11, 11, 18, 1, 12, 5, 12, 1, 18, 11, 11, 15, 11, 11, 18, 1, 12, 5, 12, 1, 18, 11, 11, 15, 11, 11, 18, 1, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 15, 5, 15, 9, 6, 11, 12, 11, 6, 9, 15, 5, 15, 6, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 1, 18, 11, 11, 15, 11, 11, 18, 1, 12, 5, 12, 1, 18, 11, 11, 15, 11, 11, 18, 1, 12, 5, 12, 1, 18, 11, 11, 15, 14, 4, 3, 7, 6, 3] : Array Nat).getD i 0

def incomingDigit (i : Nat) : Nat :=
  (#[2, 6, 7, 3, 4, 9, 9, 9, 9, 9, 1, 9, 5, 9, 1, 9, 9, 9, 9, 9, 9, 9, 1, 9, 5, 9, 1, 9, 9, 9, 9, 9, 9, 9, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 6, 9, 5, 9, 9, 6, 9, 6, 2, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 9, 2, 2, 6, 2, 2, 9, 0, 3, 0, 3, 0, 9, 2, 2, 6, 2, 2, 9, 0, 3, 0, 3, 0, 9, 2, 2, 6, 5, 0, 0, 0, 0, 1] : Array Nat).getD i 0

def reachedADigit (i : Nat) : Nat :=
  (#[3, 6, 7, 3, 4, 4, 6, 2, 2, 9, 2, 2, 6, 2, 2, 8, 2, 2, 6, 2, 2, 9, 2, 2, 6, 2, 2, 8, 2, 2, 6, 2, 2, 9, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 5, 6, 5, 0, 7, 1, 3, 2, 7, 9, 5, 6, 5, 7, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2, 2, 8, 2, 2, 6, 2, 2, 9, 2, 2, 6, 2, 2, 8, 2, 2, 6, 2, 2, 9, 2, 2, 6, 2, 2, 8, 2, 2, 6, 5, 5, 3, 7, 6, 3] : Array Nat).getD i 0

def incomingNumber : Nat := 10000562290303092262290303092262290300000000000606002696995969999999999919999999195919999999195919999943762

def reachedANumber : Nat := 36735562282262292262282262292262282299999999997565972317056570000000000229226228226229226228226229226443763

private theorem checked_cells :
    ∀ i : Fin 107,
      incomingDigit i.val ≤ 9 ∧
      columnSum incomingDigit 107 i.val = incomingRow i.val ∧
      reachedADigit i.val ≤ 9 ∧
      output incomingRow i.val = reachedADigit i.val ∧
      columnSum reachedADigit 107 i.val = controlRow 0 i.val := by
  decide

private theorem checked_scalars :
    0 < incomingDigit 106 ∧
    value incomingDigit 107 = incomingNumber ∧
    0 < reachedADigit 106 ∧
    value reachedADigit 107 = reachedANumber ∧
    carry incomingRow 107 = 0 ∧
    value incomingRow 107 = reachedANumber ∧
    reachedANumber ≠ controlNumber 0 ∧
    incomingNumber % 11 = 0 ∧ ¬ 3 ∣ incomingNumber ∧
    reachedANumber % 11 = 0 ∧ ¬ 3 ∣ reachedANumber ∧
    incomingNumber ≠ 196 ∧
    (incomingRow 0 = 3 ∧ incomingRow 1 = 6 ∧
      incomingRow 2 = 7 ∧ incomingRow 3 = 3) := by
  decide

/-- One additional nongrowth predecessor reaches the SAME oldest pair row.
The reached canonical numeral is explicitly different from the old chosen
seed; the next numeral and every later numeric/physical clause are unchanged.
The final49 fields are the original theorem's complete statement verbatim. -/
theorem growing_nine_fifteen_minimum_gap_eleven_incoming_control :
    let q := incomingRow
    let a := controlRow 0
    let b := controlRow 1
    let p := controlRow 2
    let T := nextColumns p 108
    let g := nextColumns T 108
    let e := nextColumns g 109
    let h := nextColumns e 110
    let k := nextColumns h 110
    let m := nextColumns k 110
    Canonical incomingNumber incomingDigit 107 ∧
    (∀ i, i < 107 → columnSum incomingDigit 107 i = q i) ∧
    Admissible 107 q ∧
    Canonical reachedANumber reachedADigit 107 ∧
    (∀ i, i < 107 → columnSum reachedADigit 107 i = a i) ∧
    carry q 107 = 0 ∧
    nextWidth q 107 = 107 ∧
    (∀ i, i < 107 → nextColumns q 107 i = a i) ∧
    (∀ i, i < 107 → output q i = reachedADigit i) ∧
    step incomingNumber = reachedANumber ∧
    value q 107 = reachedANumber ∧
    step reachedANumber = controlNumber 1 ∧
    reachedANumber ≠ controlNumber 0 ∧
    (incomingNumber % 11 = 0 ∧ ¬ 3 ∣ incomingNumber) ∧
    (reachedANumber % 11 = 0 ∧ ¬ 3 ∣ reachedANumber) ∧
    (value q 107 % 11 = 0 ∧ ¬ 3 ∣ value q 107) ∧
    orbit incomingNumber 1 = reachedANumber ∧
    (∀ t, t < 8 → orbit incomingNumber (t+2) = controlNumber (t+1)) ∧
    incomingNumber ≠ 196 ∧
    (q 0 = 3 ∧ q 1 = 6 ∧ q 2 = 7 ∧ q 3 = 3) ∧
    (∀ t, t < 9 → Canonical (controlNumber t) (controlDigit t) (controlWidth t)) ∧
    (∀ t, t < 9 → ∀ i, i < controlWidth t →
      columnSum (controlDigit t) (controlWidth t) i = controlRow t i) ∧
    (∀ t, t < 9 → Admissible (controlWidth t) (controlRow t)) ∧
    (∀ t, t < 8 →
      carry (controlRow t) (controlWidth t) = controlClock t ∧
      nextWidth (controlRow t) (controlWidth t) = controlWidth (t+1) ∧
      ∀ i, i < controlWidth (t+1) →
        nextColumns (controlRow t) (controlWidth t) i = controlRow (t+1) i) ∧
    (∀ t, t < 8 → step (controlNumber t) = controlNumber (t+1)) ∧
    (∀ t, t < 8 →
      value (controlRow t) (controlWidth t) = controlNumber (t+1)) ∧
    (∀ t, t < 9 → orbit (controlNumber 0) t = controlNumber t) ∧
    (∀ t, t < 9 → controlNumber t % 11 = 0 ∧ ¬ 3 ∣ controlNumber t) ∧
    (∀ t, t < 9 →
      value (controlRow t) (controlWidth t) % 11 = 0 ∧
      ¬ 3 ∣ value (controlRow t) (controlWidth t)) ∧
    controlNumber 0 ≠ 196 ∧
    carry a 107 = 0 ∧
    carry b 107 = 1 ∧
    carry p 108 = 0 ∧
    nextWidth a 107 = 107 ∧
    nextWidth b 107 = 108 ∧
    nextWidth p 108 = 108 ∧
    (a 0 = 6 ∧ a 1 = 12 ∧ a 2 = 14 ∧ a 3 = 6) ∧
    (carry a 1 = 0 ∧ carry a 2 = 1 ∧ carry a 3 = 1 ∧ carry a 4 = 0 ∧
      carry a 106 = 1 ∧ carry a 105 = 1 ∧ carry a 104 = 0 ∧ carry a 103 = 1) ∧
    (b 0 = 13 ∧ b 1 = 5 ∧ b 2 = 9 ∧ b 3 = 14) ∧
    (carry b 1 = 1 ∧ carry b 2 = 0 ∧ carry b 3 = 0 ∧ carry b 4 = 1 ∧
      carry b 106 = 0 ∧ carry b 105 = 1 ∧ carry b 104 = 1 ∧ carry b 103 = 0) ∧
    (p 0 = 4 ∧ p 1 = 9 ∧ p 2 = 15 ∧ p 3 = 4) ∧
    (carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1 ∧ carry p 4 = 0 ∧
      carry p 107 = 1 ∧ carry p 106 = 1 ∧ carry p 105 = 0 ∧ carry p 104 = 0) ∧
    (T 0 = 9 ∧ T 1 = 9 ∧ T 2 = 10) ∧
    (∀ i, 3 ≤ i → i < 47 → T i = 9) ∧
    T 47 = 4 ∧
    ((47 : Nat) ≤ 108 ∧ (6 : Nat) ≤ 47 ∧ (47 : Nat) < 108-4 ∧
      (108 : Nat) = 2*54 ∧ (54 : Nat) = 47+7) ∧
    (T 48 = 17 ∧ T 49 = 16 ∧ T 50 = 5 ∧
      T 51 = 9 ∧ T 52 = 13 ∧ T 53 = 2) ∧
    carry T 108 = 1 ∧
    nextWidth T 108 = 109 ∧
    carry g 109 = 1 ∧
    nextWidth g 109 = 110 ∧
    carry e 110 = 0 ∧
    nextWidth e 110 = 110 ∧
    carry h 110 = 0 ∧
    nextWidth h 110 = 110 ∧
    carry k 110 = 0 ∧
    nextWidth k 110 = 110 ∧
    e 48 = 8 ∧
    e 49 = 9 ∧
    (∀ i, 49 ≤ i → i < 54 → e i = 9) ∧
    e 54 = 10 ∧
    (∀ i, i < 110 → m i ≤ 9) ∧
    (∀ i, i < 108 → T i = controlRow 3 i) ∧
    (∀ i, i < 109 → g i = controlRow 4 i) ∧
    (∀ i, i < 110 → e i = controlRow 5 i) ∧
    (∀ i, i < 110 → h i = controlRow 6 i) ∧
    (∀ i, i < 110 → k i = controlRow 7 i) ∧
    (∀ i, i < 110 → m i = controlRow 8 i) ∧
    (let X := nextWidth T 108
     let E := nextColumns g X
     let N := nextWidth g X
     carry E N = 0 ∧
       carry (nextColumns E N) N = 0 ∧
       carry (nextColumns (nextColumns E N) N) N = 0 ∧
       (∀ i, i < N → nextColumns (nextColumns (nextColumns E N) N) N i ≤ 9) ∧
       E (47+1) = 8 ∧ E (47+2) = 9 ∧
       (∀ i, 47+2 ≤ i → i < 54 → E i = 9) ∧ E 54 = 10) := by
  dsimp only
  have hOld := growing_nine_fifteen_minimum_gap_divisible_eleven_control
  have hnumeric := hOld.2.2.2.2.1
  have hvalues := hOld.2.2.2.2.2.1
  obtain ⟨hLeadQ, hValQ, hLeadA, hValA, hCarry, hPair, hDiff,
    hModQ, hNonQ, hModA, hNonA, hNot196, hHead⟩ := checked_scalars
  have hDigitQ : ∀ i, i < 107 → incomingDigit i ≤ 9 := by
    intro i hi
    exact (checked_cells ⟨i, hi⟩).1
  have hRepQ : ∀ i, i < 107 →
      columnSum incomingDigit 107 i = incomingRow i := by
    intro i hi
    exact (checked_cells ⟨i, hi⟩).2.1
  have hDigitA : ∀ i, i < 107 → reachedADigit i ≤ 9 := by
    intro i hi
    exact (checked_cells ⟨i, hi⟩).2.2.1
  have hOutput : ∀ i, i < 107 → output incomingRow i = reachedADigit i := by
    intro i hi
    exact (checked_cells ⟨i, hi⟩).2.2.2.1
  have hRepA : ∀ i, i < 107 →
      columnSum reachedADigit 107 i = controlRow 0 i := by
    intro i hi
    exact (checked_cells ⟨i, hi⟩).2.2.2.2
  have hCanQ : Canonical incomingNumber incomingDigit 107 :=
    ⟨by decide, hDigitQ, hLeadQ, hValQ⟩
  have hCanA : Canonical reachedANumber reachedADigit 107 :=
    ⟨by decide, hDigitA, hLeadA, hValA⟩
  have hAdmQ : Admissible 107 incomingRow :=
    NormalizationBridge.admissible_congr 107
      (columnSum incomingDigit 107) incomingRow
      (NormalizationBridge.canonical_admissible incomingNumber incomingDigit 107 hCanQ)
      hRepQ
  have hWidth : nextWidth incomingRow 107 = 107 := by
    simp only [nextWidth, hCarry, if_true]
  have hNext : ∀ i, i < 107 →
      nextColumns incomingRow 107 i = controlRow 0 i := by
    intro i hi
    have hm : 107-1-i < 107 := by omega
    simp only [nextColumns, hCarry, if_true, columnSum, reflected]
    rw [hOutput i hi, hOutput (107-1-i) hm]
    exact hRepA i hi
  have hStep0 : step incomingNumber = reachedANumber :=
    (step_eq_word_value incomingNumber incomingDigit incomingRow 107 hCanQ hRepQ).trans hPair
  have hStep1 : step reachedANumber = controlNumber 1 :=
    (step_eq_word_value reachedANumber reachedADigit (controlRow 0) 107 hCanA hRepA).trans
      (hvalues 0 (by decide))
  have hPairMods :
      value incomingRow 107 % 11 = 0 ∧ ¬ 3 ∣ value incomingRow 107 := by
    rw [hPair]
    exact ⟨hModA, hNonA⟩
  have hFirst : orbit incomingNumber 1 = reachedANumber := hStep0
  have hTwo : orbit incomingNumber 2 = controlNumber 1 := by
    change step (step incomingNumber) = controlNumber 1
    rw [hStep0, hStep1]
  have hShift : ∀ t, t < 8 →
      orbit incomingNumber (t+2) = controlNumber (t+1) := by
    intro t
    induction t with
    | zero => intro _; exact hTwo
    | succ t ih =>
      intro ht
      change step (orbit incomingNumber (t+2)) = controlNumber (t+1+1)
      rw [ih (by omega), hnumeric (t+1) (by omega)]
  exact ⟨hCanQ,
    hRepQ,
    hAdmQ,
    hCanA,
    hRepA,
    hCarry,
    hWidth,
    hNext,
    hOutput,
    hStep0,
    hPair,
    hStep1,
    hDiff,
    ⟨hModQ, hNonQ⟩,
    ⟨hModA, hNonA⟩,
    hPairMods,
    hFirst,
    hShift,
    hNot196,
    hHead,
    hOld⟩

#print axioms growing_nine_fifteen_minimum_gap_eleven_incoming_control

end P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineFifteenMinimumGapElevenIncomingControl
