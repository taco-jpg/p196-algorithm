import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
A fixed growing-source six-row control for the residual17/16/2 branch.
The full continuation has twelve canonical numbers and eleven actual
reverse-add edges, with j=22 and the F8 first exit at v=29.
All twelve numbers are divisible by11 and not divisible by3.
This is an arbitrary canonical input, not an occurrence in the196 orbit.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option synthInstance.maxSize 8192

def controlRow (t i : Nat) : Nat :=
  match t with
  | 0 => (#[16, 6, 2, 3, 5, 9, 11, 0, 0, 4, 7, 9, 15, 5, 7, 4, 0, 0, 6, 9, 10, 7, 4, 7, 3, 5, 18, 6, 18, 5, 3, 7, 4, 7, 10, 9, 6, 0, 0, 4, 7, 5, 15, 9, 7, 4, 0, 0, 11, 9, 5, 3, 2, 6, 16] : Array Nat).getD i 0
  | 1 => (#[7, 13, 8, 5, 8, 15, 1, 2, 0, 4, 11, 17, 5, 11, 12, 11, 4, 0, 6, 16, 0, 8, 11, 11, 10, 8, 14, 15, 15, 14, 8, 10, 11, 11, 8, 0, 16, 6, 0, 4, 11, 12, 11, 5, 17, 11, 4, 0, 2, 1, 15, 8, 5, 8, 13, 7] : Array Nat).getD i 0
  | 2 => (#[15, 6, 17, 10, 17, 10, 3, 4, 0, 9, 3, 15, 12, 3, 6, 3, 9, 0, 13, 12, 1, 17, 3, 4, 1, 18, 9, 12, 12, 9, 18, 1, 4, 3, 17, 1, 12, 13, 0, 9, 3, 6, 3, 12, 15, 3, 9, 0, 4, 3, 10, 17, 10, 17, 6, 15] : Array Nat).getD i 0
  | 3 => (#[6, 12, 14, 9, 9, 9, 4, 7, 4, 9, 12, 9, 9, 6, 9, 9, 12, 9, 4, 7, 4, 9, 11, 7, 5, 10, 9, 3, 6, 3, 9, 10, 5, 7, 11, 9, 4, 7, 4, 9, 12, 9, 9, 6, 9, 9, 12, 9, 4, 7, 4, 9, 9, 9, 14, 12, 6] : Array Nat).getD i 0
  | 4 => (#[13, 5, 9, 9, 9, 9, 9, 14, 9, 9, 4, 9, 9, 14, 9, 9, 4, 9, 9, 14, 9, 9, 2, 15, 11, 0, 9, 7, 12, 7, 9, 0, 11, 15, 2, 9, 9, 14, 9, 9, 4, 9, 9, 14, 9, 9, 4, 9, 9, 14, 9, 9, 9, 9, 9, 5, 13] : Array Nat).getD i 0
  | 5 => (#[4, 9, 15, 9, 9, 9, 9, 4, 4, 9, 14, 14, 9, 4, 4, 9, 14, 14, 9, 4, 4, 9, 12, 8, 8, 2, 9, 16, 10, 10, 16, 9, 2, 8, 8, 12, 9, 4, 4, 9, 14, 14, 9, 4, 4, 9, 14, 14, 9, 4, 4, 9, 9, 9, 9, 15, 9, 4] : Array Nat).getD i 0
  | 6 => (#[9, 9, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 17, 16, 5, 9, 13, 2, 2, 13, 9, 5, 16, 17, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 9, 9] : Array Nat).getD i 0
  | 7 => (#[10, 9, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 14, 12, 15, 12, 15, 3, 6, 4, 6, 3, 15, 12, 15, 12, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9, 10] : Array Nat).getD i 0
  | 8 => (#[1, 0, 10, 0, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 8, 9, 9, 9, 9, 9, 10, 10, 9, 9, 9, 9, 9, 8, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 0, 10, 0, 1] : Array Nat).getD i 0
  | 9 => (#[2, 1, 0, 2, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 17, 9, 9, 9, 9, 9, 1, 1, 9, 9, 9, 9, 9, 17, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 2, 0, 1, 2] : Array Nat).getD i 0
  | 10 => (#[4, 2, 0, 4, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 14, 9, 9, 9, 9, 9, 3, 3, 9, 9, 9, 9, 9, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 4, 0, 2, 4] : Array Nat).getD i 0
  | 11 => (#[8, 4, 0, 8, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 9, 9, 9, 9, 9, 7, 7, 9, 9, 9, 9, 9, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3, 8, 0, 4, 8] : Array Nat).getD i 0
  | _ => 0

def controlWidth (t : Nat) : Nat :=
  (#[55, 56, 56, 57, 57, 58, 58, 59, 60, 60, 60, 60] : Array Nat).getD t 0

def controlClock (t : Nat) : Nat :=
  (#[1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0] : Array Nat).getD t 0

def controlDigit (t i : Nat) : Nat :=
  match t with
  | 0 => (#[8, 3, 1, 1, 2, 4, 5, 0, 0, 2, 3, 4, 7, 2, 3, 2, 0, 0, 3, 4, 5, 3, 2, 3, 1, 2, 9, 3, 9, 3, 2, 4, 2, 4, 5, 5, 3, 0, 0, 2, 4, 3, 8, 5, 4, 2, 0, 0, 6, 5, 3, 2, 1, 3, 8] : Array Nat).getD i 0
  | 1 => (#[6, 7, 2, 3, 5, 9, 1, 1, 0, 4, 7, 9, 5, 6, 7, 4, 0, 0, 6, 9, 0, 8, 4, 7, 3, 5, 8, 7, 8, 6, 3, 7, 4, 7, 0, 0, 7, 0, 0, 4, 7, 5, 5, 0, 8, 4, 0, 0, 1, 0, 6, 3, 2, 6, 6, 1] : Array Nat).getD i 0
  | 2 => (#[7, 3, 9, 5, 8, 5, 2, 2, 0, 4, 1, 8, 6, 1, 3, 2, 5, 0, 6, 6, 1, 8, 1, 2, 1, 9, 4, 6, 6, 5, 9, 0, 2, 2, 9, 0, 6, 7, 0, 4, 1, 3, 2, 6, 7, 2, 5, 0, 2, 1, 5, 9, 5, 8, 3, 8] : Array Nat).getD i 0
  | 3 => (#[5, 7, 7, 1, 8, 1, 4, 4, 0, 9, 3, 5, 3, 4, 6, 3, 9, 0, 3, 3, 2, 7, 4, 4, 1, 8, 0, 3, 3, 0, 9, 2, 4, 3, 7, 2, 2, 4, 1, 9, 3, 6, 3, 2, 6, 4, 9, 0, 4, 3, 0, 8, 1, 8, 7, 5, 1] : Array Nat).getD i 0
  | 4 => (#[6, 2, 5, 0, 0, 0, 5, 7, 4, 9, 2, 0, 0, 7, 9, 9, 2, 0, 5, 7, 4, 9, 1, 8, 5, 0, 0, 4, 6, 3, 9, 0, 6, 7, 1, 0, 5, 7, 4, 9, 2, 0, 0, 7, 9, 9, 2, 0, 5, 7, 4, 9, 9, 9, 4, 3, 7] : Array Nat).getD i 0
  | 5 => (#[3, 6, 9, 9, 9, 9, 9, 4, 0, 0, 5, 9, 9, 4, 0, 0, 5, 9, 9, 4, 0, 0, 3, 5, 2, 1, 9, 7, 2, 8, 9, 0, 1, 6, 3, 9, 9, 4, 0, 0, 5, 9, 9, 4, 0, 0, 5, 9, 9, 4, 0, 0, 0, 0, 0, 6, 3, 1] : Array Nat).getD i 0
  | 6 => (#[4, 9, 5, 0, 0, 0, 0, 5, 4, 9, 4, 5, 0, 5, 4, 9, 4, 5, 0, 5, 4, 9, 2, 9, 8, 2, 9, 6, 1, 1, 7, 0, 3, 8, 8, 2, 0, 5, 4, 9, 4, 5, 0, 5, 4, 9, 4, 5, 0, 5, 4, 9, 9, 9, 9, 5, 0, 5] : Array Nat).getD i 0
  | 7 => (#[9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 7, 7, 6, 9, 3, 3, 2, 3, 0, 6, 6, 8, 5, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 1] : Array Nat).getD i 0
  | 8 => (#[0, 0, 1, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 3, 6, 3, 6, 4, 6, 4, 6, 3, 5, 3, 6, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 9, 0, 1] : Array Nat).getD i 0
  | 9 => (#[1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 8, 9, 9, 9, 9, 9, 0, 1, 0, 0, 0, 0, 0, 9, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 1, 0, 1, 1] : Array Nat).getD i 0
  | 10 => (#[2, 1, 0, 2, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 7, 0, 0, 0, 0, 0, 2, 1, 9, 9, 9, 9, 9, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 2] : Array Nat).getD i 0
  | 11 => (#[4, 2, 0, 4, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 0, 0, 0, 0, 0, 4, 3, 9, 9, 9, 9, 9, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 2, 4] : Array Nat).getD i 0
  | _ => 0

def controlNumber (t : Nat) : Nat :=
  match t with
  | 0 => 8312356002458342003554242393921323543002327432005421138
  | 1 => 16623601004805574007007473687853748096004765974011953276
  | 2 => 83859512052762314076092209566491218166052316814022585937
  | 3 => 157818034094623639142273429033081447233093643539044181775
  | 4 => 734999475029970029475017609364005819475029970029475000526
  | 5 => 1360000049950049950049936109827912530049950049950049999963
  | 6 => 5059999450549450549450288307116928929450549450549450000594
  | 7 => 10009999999999999999999586603233967750000000000000000000099
  | 8 => 109010000000000000000005363536464636349999999999999999990100
  | 9 => 110109999999999999999949000001099999850000000000000000001001
  | 10 => 210210000000000000000007999991200000799999999999999999902012
  | 11 => 420420000000000000000004999993400000499999999999999999914024
  | _ => 0

private theorem checked_digit_cells :
    ∀ t : Fin 12,
      (List.range (controlWidth t.val)).all (fun i => decide
        (controlDigit t.val i ≤ 9 ∧
          columnSum (controlDigit t.val) (controlWidth t.val) i =
            controlRow t.val i)) = true := by
  decide

private theorem checked_canonical_scalars :
    ∀ t : Fin 12,
      0 < controlWidth t.val ∧
      0 < controlDigit t.val (controlWidth t.val-1) ∧
      DecimalDigits.value (controlDigit t.val) (controlWidth t.val) =
        controlNumber t.val ∧
      controlNumber t.val % 11 = 0 ∧
      ¬ 3 ∣ controlNumber t.val := by
  decide

private theorem checked_physical_edges :
    ∀ t : Fin 11,
      carry (controlRow t.val) (controlWidth t.val) = controlClock t.val ∧
      nextWidth (controlRow t.val) (controlWidth t.val) = controlWidth (t.val+1) ∧
      (List.range (controlWidth (t.val+1))).all (fun i => decide
        (nextColumns (controlRow t.val) (controlWidth t.val) i =
          controlRow (t.val+1) i)) = true := by
  decide

private theorem checked_values :
    ∀ t : Fin 11,
      DecimalDigits.value (controlRow t.val) (controlWidth t.val) =
        controlNumber (t.val+1) := by
  decide

private theorem checked_current_profile :
    let p := controlRow 5
    p 0 = 4 ∧ p 1 = 9 ∧ p 2 = 15 ∧ p 3 = 9 ∧
    carry p 1 = 0 ∧ carry p 2 = 0 ∧ carry p 3 = 1 ∧ carry p 4 = 1 ∧
    carry p 57 = 1 ∧ carry p 56 = 1 ∧
    carry p 55 = 0 ∧ carry p 54 = 0 := by
  decide

private theorem checked_earlier_heads :
    let s := controlRow 0
    let r := controlRow 1
    let q := controlRow 2
    let a := controlRow 3
    let b := controlRow 4
    s 0 = 16 ∧
    s 1 = 6 ∧
    s 2 = 2 ∧
    s 3 = 3 ∧
    r 0 = 7 ∧
    r 1 = 13 ∧
    r 2 = 8 ∧
    r 3 = 5 ∧
    q 0 = 15 ∧
    q 1 = 6 ∧
    q 2 = 17 ∧
    q 3 = 10 ∧
    a 0 = 6 ∧
    a 1 = 12 ∧
    a 2 = 14 ∧
    a 3 = 9 ∧
    b 0 = 13 ∧
    b 1 = 5 ∧
    b 2 = 9 ∧
    b 3 = 9 := by
  decide

private theorem checked_row_moduli :
    ∀ t : Fin 12,
      DecimalDigits.value (controlRow t.val) (controlWidth t.val) % 11 = 0 ∧
      ¬ 3 ∣ DecimalDigits.value (controlRow t.val) (controlWidth t.val) := by
  decide

private theorem checked_target_scalars :
    controlRow 6 0 = 9 ∧ controlRow 6 1 = 9 ∧ controlRow 6 2 = 10 ∧
    controlRow 6 22 = 4 ∧ controlRow 6 23 = 17 ∧
    controlRow 6 24 = 16 ∧ controlRow 6 25 = 5 ∧
    controlRow 6 26 = 9 ∧ controlRow 6 27 = 13 ∧ controlRow 6 28 = 2 ∧
    controlRow 8 23 = 8 ∧ controlRow 8 24 = 9 ∧ controlRow 8 29 = 10 ∧
    controlRow 9 29 = 1 ∧ controlRow 10 29 = 3 ∧ controlRow 11 29 = 7 := by
  decide

private theorem checked_target_collar :
    (List.range 22).all
      (fun i => decide (3 ≤ i → controlRow 6 i = 9)) = true := by
  decide

private theorem checked_f8_collar :
    (List.range 29).all
      (fun i => decide (24 ≤ i → controlRow 8 i = 9)) = true := by
  decide

private theorem checked_final_small :
    (List.range 60).all (fun i => decide (controlRow 11 i ≤ 9)) = true := by
  decide

private theorem checked_sequences :
    (List.range 12).map controlWidth = [55, 56, 56, 57, 57, 58, 58, 59, 60, 60, 60, 60] ∧
    (List.range 11).map controlClock = [1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0] ∧
    (List.range 12).map controlNumber =
      [8312356002458342003554242393921323543002327432005421138, 16623601004805574007007473687853748096004765974011953276, 83859512052762314076092209566491218166052316814022585937, 157818034094623639142273429033081447233093643539044181775, 734999475029970029475017609364005819475029970029475000526, 1360000049950049950049936109827912530049950049950049999963, 5059999450549450549450288307116928929450549450549450000594, 10009999999999999999999586603233967750000000000000000000099, 109010000000000000000005363536464636349999999999999999990100, 110109999999999999999949000001099999850000000000000000001001, 210210000000000000000007999991200000799999999999999999902012, 420420000000000000000004999993400000499999999999999999914024] := by
  decide

private theorem digit_cells
    (t : Nat) (ht : t < 12) (i : Nat)
    (hi : i < controlWidth t) :
    controlDigit t i ≤ 9 ∧
      columnSum (controlDigit t) (controlWidth t) i = controlRow t i := by
  exact of_decide_eq_true
    ((List.all_eq_true.mp (checked_digit_cells ⟨t, ht⟩))
      i (List.mem_range.mpr hi))

private theorem canonical_rows (t : Nat) (ht : t < 12) :
    Canonical (controlNumber t) (controlDigit t) (controlWidth t) := by
  have h := checked_canonical_scalars ⟨t, ht⟩
  exact ⟨h.1, fun i hi => (digit_cells t ht i hi).1,
    h.2.1, h.2.2.1⟩

private theorem represented_rows (t : Nat) (ht : t < 12) :
    ∀ i, i < controlWidth t →
      columnSum (controlDigit t) (controlWidth t) i = controlRow t i := by
  intro i hi
  exact (digit_cells t ht i hi).2

private theorem admissible_rows (t : Nat) (ht : t < 12) :
    Admissible (controlWidth t) (controlRow t) := by
  exact NormalizationBridge.admissible_congr (controlWidth t)
    (columnSum (controlDigit t) (controlWidth t)) (controlRow t)
    (NormalizationBridge.canonical_admissible
      (controlNumber t) (controlDigit t) (controlWidth t)
      (canonical_rows t ht))
    (represented_rows t ht)

private theorem finite_edge
    (q r : Nat → Nat) (L W c : Nat)
    (h : carry q L = c ∧ nextWidth q L = W ∧
      (List.range W).all (fun i => decide (nextColumns q L i = r i)) = true) :
    carry q L = c ∧ nextWidth q L = W ∧
      ∀ i, i < W → nextColumns q L i = r i := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro i hi
  exact of_decide_eq_true ((List.all_eq_true.mp h.2.2) i (List.mem_range.mpr hi))

private theorem physical_edges (t : Nat) (ht : t < 11) :
    carry (controlRow t) (controlWidth t) = controlClock t ∧
    nextWidth (controlRow t) (controlWidth t) = controlWidth (t+1) ∧
    ∀ i, i < controlWidth (t+1) →
      nextColumns (controlRow t) (controlWidth t) i = controlRow (t+1) i := by
  exact finite_edge _ _ _ _ _ (checked_physical_edges ⟨t, ht⟩)

private theorem numeric_steps (t : Nat) (ht : t < 11) :
    step (controlNumber t) = controlNumber (t+1) := by
  exact (step_eq_word_value (controlNumber t) (controlDigit t)
    (controlRow t) (controlWidth t) (canonical_rows t (by omega))
    (represented_rows t (by omega))).trans (checked_values ⟨t, ht⟩)

private theorem numeric_reached :
    ∀ t, t < 12 → orbit (controlNumber 0) t = controlNumber t := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    change step (orbit (controlNumber 0) t) = controlNumber (t+1)
    rw [ih (by omega), numeric_steps t (by omega)]

private theorem add_pair_congr {a b c d : Nat}
    (hab : a = b) (hcd : c = d) : a + c = b + d := by
  cases hab
  cases hcd
  rfl

/-- Transfer only the physical finite prefix. Infinite tails of the literal
row and its actual successor need not agree. -/
private theorem transfer_edge
    (q r s : Nat → Nat) (L W c : Nat)
    (hagree : ∀ i, i < L → q i = r i)
    (hs : carry r L = c ∧ nextWidth r L = W ∧
      ∀ i, i < W → nextColumns r L i = s i) :
    carry q L = c ∧ nextWidth q L = W ∧
      ∀ i, i < W → nextColumns q L i = s i := by
  have hcarry : carry q L = carry r L :=
    carry_congr_upto q r L hagree L (Nat.le_refl L)
  refine ⟨hcarry.trans hs.1, ?_, ?_⟩
  · simpa only [nextWidth, hcarry] using hs.2.1
  · intro i hi
    have he : nextColumns q L i = nextColumns r L i := by
      by_cases hz : carry r L = 0
      · have hWL : W = L := by
          simpa only [nextWidth, hz, if_true] using hs.2.1.symm
        have hiL : i < L := by omega
        have href : L-1-i < L := by omega
        simpa only [nextColumns, hcarry, hz, if_true, columnSum, reflected] using
          add_pair_congr
            (output_congr_upto q r L hagree i hiL)
            (output_congr_upto q r L hagree (L-1-i) href)
      · simpa only [nextColumns, hcarry, hz, if_false, columnSum, reflected] using
          add_pair_congr
            (extended_congr_upto q r L hagree i)
            (extended_congr_upto q r L hagree (L+1-1-i))
    exact he.trans (hs.2.2 i hi)

/-- A complete growing-source six-row history realizes the residual tail
while retaining a3=9, all canonical numerals, all physical joins and the
full F8/exit10/three-nongrowth/final-small continuation. -/
theorem six_row_growing_residual_history_control :
    let s := controlRow 0
    let r := controlRow 1
    let q := controlRow 2
    let a := controlRow 3
    let b := controlRow 4
    let p := controlRow 5
    let T := nextColumns p 58
    let g := nextColumns T 58
    let e := nextColumns g 59
    let h := nextColumns e 60
    let k := nextColumns h 60
    let m := nextColumns k 60
    (∀ t, t < 12 → Canonical (controlNumber t)
      (controlDigit t) (controlWidth t)) ∧
    (∀ t, t < 12 → ∀ i, i < controlWidth t →
      columnSum (controlDigit t) (controlWidth t) i = controlRow t i) ∧
    (∀ t, t < 12 → Admissible (controlWidth t) (controlRow t)) ∧
    (∀ t, t < 11 →
      carry (controlRow t) (controlWidth t) = controlClock t ∧
      nextWidth (controlRow t) (controlWidth t) = controlWidth (t+1) ∧
      ∀ i, i < controlWidth (t+1) →
        nextColumns (controlRow t) (controlWidth t) i = controlRow (t+1) i) ∧
    (∀ t, t < 11 → step (controlNumber t) = controlNumber (t+1)) ∧
    (∀ t, t < 12 → orbit (controlNumber 0) t = controlNumber t) ∧
    (∀ t, t < 12 → controlNumber t % 11 = 0 ∧ ¬ 3 ∣ controlNumber t) ∧
    (∀ t, t < 12 → DecimalDigits.value (controlRow t) (controlWidth t) % 11 = 0 ∧
      ¬ 3 ∣ DecimalDigits.value (controlRow t) (controlWidth t)) ∧
    (∀ t, t < 11 → DecimalDigits.value (controlRow t) (controlWidth t) =
      controlNumber (t+1)) ∧
    (List.range 12).map controlWidth = [55, 56, 56, 57, 57, 58, 58, 59, 60, 60, 60, 60] ∧
    (List.range 11).map controlClock = [1, 0, 1, 0, 1, 0, 1, 1, 0, 0, 0] ∧
    (List.range 12).map controlNumber =
      [8312356002458342003554242393921323543002327432005421138, 16623601004805574007007473687853748096004765974011953276, 83859512052762314076092209566491218166052316814022585937, 157818034094623639142273429033081447233093643539044181775, 734999475029970029475017609364005819475029970029475000526, 1360000049950049950049936109827912530049950049950049999963, 5059999450549450549450288307116928929450549450549450000594, 10009999999999999999999586603233967750000000000000000000099, 109010000000000000000005363536464636349999999999999999990100, 110109999999999999999949000001099999850000000000000000001001, 210210000000000000000007999991200000799999999999999999902012, 420420000000000000000004999993400000499999999999999999914024] ∧
    controlNumber 0 = 8312356002458342003554242393921323543002327432005421138 ∧
    carry s 55 = 1 ∧
    nextWidth s 55 = 56 ∧
    (∀ i, i < 56 → nextColumns s 55 i = r i) ∧
    carry r 56 = 0 ∧
    nextWidth r 56 = 56 ∧
    (∀ i, i < 56 → nextColumns r 56 i = q i) ∧
    carry q 56 = 1 ∧
    nextWidth q 56 = 57 ∧
    (∀ i, i < 57 → nextColumns q 56 i = a i) ∧
    carry a 57 = 0 ∧
    nextWidth a 57 = 57 ∧
    (∀ i, i < 57 → nextColumns a 57 i = b i) ∧
    carry b 57 = 1 ∧
    nextWidth b 57 = 58 ∧
    (∀ i, i < 58 → nextColumns b 57 i = p i) ∧
    carry p 58 = 0 ∧
    nextWidth p 58 = 58 ∧
    p 0 = 4 ∧
    p 1 = 9 ∧
    p 2 = 15 ∧
    p 3 = 9 ∧
    carry p 1 = 0 ∧
    carry p 2 = 0 ∧
    carry p 3 = 1 ∧
    carry p 4 = 1 ∧
    carry p 57 = 1 ∧
    carry p 56 = 1 ∧
    carry p 55 = 0 ∧
    carry p 54 = 0 ∧
    s 0 = 16 ∧
    s 1 = 6 ∧
    s 2 = 2 ∧
    s 3 = 3 ∧
    r 0 = 7 ∧
    r 1 = 13 ∧
    r 2 = 8 ∧
    r 3 = 5 ∧
    q 0 = 15 ∧
    q 1 = 6 ∧
    q 2 = 17 ∧
    q 3 = 10 ∧
    a 0 = 6 ∧
    a 1 = 12 ∧
    a 2 = 14 ∧
    a 3 = 9 ∧
    b 0 = 13 ∧
    b 1 = 5 ∧
    b 2 = 9 ∧
    b 3 = 9 ∧
    carry T 58 = 1 ∧
    nextWidth T 58 = 59 ∧
    carry g 59 = 1 ∧
    nextWidth g 59 = 60 ∧
    carry e 60 = 0 ∧
    nextWidth e 60 = 60 ∧
    carry h 60 = 0 ∧
    nextWidth h 60 = 60 ∧
    carry k 60 = 0 ∧
    nextWidth k 60 = 60 ∧
    T 0 = 9 ∧
    T 1 = 9 ∧
    T 2 = 10 ∧
    (∀ i, 3 ≤ i → i < 22 → T i = 9) ∧
    T 22 = 4 ∧
    T 23 = 17 ∧
    T 24 = 16 ∧
    T 25 = 5 ∧
    T 26 = 9 ∧
    T 27 = 13 ∧
    T 28 = 2 ∧
    e 23 = 8 ∧
    e 24 = 9 ∧
    (∀ i, 24 ≤ i → i < 29 → e i = 9) ∧
    e 29 = 10 ∧
    h 29 = 1 ∧
    k 29 = 3 ∧
    m 29 = 7 ∧
    (∀ i, i < 60 → m i ≤ 9) ∧
    (∀ i, i < 58 → T i = controlRow 6 i) ∧
    (∀ i, i < 59 → g i = controlRow 7 i) ∧
    (∀ i, i < 60 → e i = controlRow 8 i) ∧
    (∀ i, i < 60 → h i = controlRow 9 i) ∧
    (∀ i, i < 60 → k i = controlRow 10 i) ∧
    (∀ i, i < 60 → m i = controlRow 11 i) ∧
    (14 : Nat) ≤ 22 ∧
    (58 : Nat) = 2*29 ∧
    (29 : Nat) = 22+7 ∧
    (58 : Nat) = 2*22+14 ∧
    (let X := nextWidth T 58
     let E := nextColumns g X
     let N := nextWidth g X
     carry E N = 0 ∧
       carry (nextColumns E N) N = 0 ∧
       carry (nextColumns (nextColumns E N) N) N = 0 ∧
       (∀ i, i < N → nextColumns (nextColumns (nextColumns E N) N) N i ≤ 9) ∧
       E (22+1) = 8 ∧ E (22+2) = 9 ∧
       (∀ i, 22+2 ≤ i → i < 29 → E i = 9) ∧ E 29 = 10) := by
  dsimp only
  let s := controlRow 0
  let r := controlRow 1
  let q := controlRow 2
  let a := controlRow 3
  let b := controlRow 4
  let p := controlRow 5
  let T := nextColumns p 58
  let g := nextColumns T 58
  let e := nextColumns g 59
  let h := nextColumns e 60
  let k := nextColumns h 60
  let m := nextColumns k 60
  have hSR := physical_edges 0 (by decide)
  have hRQ := physical_edges 1 (by decide)
  have hQA := physical_edges 2 (by decide)
  have hAB := physical_edges 3 (by decide)
  have hBP := physical_edges 4 (by decide)
  have hPT := physical_edges 5 (by decide)
  have hT : ∀ i, i < 58 → T i = controlRow 6 i := hPT.2.2
  have hTG := transfer_edge T (controlRow 6) (controlRow 7) 58 59 1 hT
    (physical_edges 6 (by decide))
  have hg : ∀ i, i < 59 → g i = controlRow 7 i := hTG.2.2
  have hGE := transfer_edge g (controlRow 7) (controlRow 8) 59 60 1 hg
    (physical_edges 7 (by decide))
  have he : ∀ i, i < 60 → e i = controlRow 8 i := hGE.2.2
  have hEH := transfer_edge e (controlRow 8) (controlRow 9) 60 60 0 he
    (physical_edges 8 (by decide))
  have hh : ∀ i, i < 60 → h i = controlRow 9 i := hEH.2.2
  have hHK := transfer_edge h (controlRow 9) (controlRow 10) 60 60 0 hh
    (physical_edges 9 (by decide))
  have hk : ∀ i, i < 60 → k i = controlRow 10 i := hHK.2.2
  have hKM := transfer_edge k (controlRow 10) (controlRow 11) 60 60 0 hk
    (physical_edges 10 (by decide))
  have hm : ∀ i, i < 60 → m i = controlRow 11 i := hKM.2.2
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11⟩ :=
    checked_current_profile
  obtain ⟨hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7, hh8, hh9, hh10, hh11, hh12, hh13, hh14, hh15, hh16, hh17, hh18, hh19⟩ :=
    checked_earlier_heads
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15⟩ :=
    checked_target_scalars
  have hmods : ∀ t, t < 12 →
      controlNumber t % 11 = 0 ∧ ¬ 3 ∣ controlNumber t := by
    intro t ht
    exact (checked_canonical_scalars ⟨t, ht⟩).2.2.2
  have hrowmods : ∀ t, t < 12 →
      DecimalDigits.value (controlRow t) (controlWidth t) % 11 = 0 ∧
      ¬ 3 ∣ DecimalDigits.value (controlRow t) (controlWidth t) := by
    intro t ht
    exact checked_row_moduli ⟨t, ht⟩
  have hvalues : ∀ t, t < 11 →
      DecimalDigits.value (controlRow t) (controlWidth t) = controlNumber (t+1) := by
    intro t ht
    exact checked_values ⟨t, ht⟩
  have hprefix : ∀ i, 3 ≤ i → i < 22 → T i = 9 := by
    intro i hlo hi
    have hs : 3 ≤ i → controlRow 6 i = 9 :=
      of_decide_eq_true
        ((List.all_eq_true.mp checked_target_collar) i (List.mem_range.mpr hi))
    exact (hT i (by omega)).trans (hs hlo)
  have hcollar : ∀ i, 24 ≤ i → i < 29 → e i = 9 := by
    intro i hlo hi
    have hs : 24 ≤ i → controlRow 8 i = 9 :=
      of_decide_eq_true
        ((List.all_eq_true.mp checked_f8_collar) i (List.mem_range.mpr hi))
    exact (he i (by omega)).trans (hs hlo)
  have hsmall : ∀ i, i < 60 → m i ≤ 9 := by
    intro i hi
    have hs : controlRow 11 i ≤ 9 :=
      of_decide_eq_true
        ((List.all_eq_true.mp checked_final_small) i (List.mem_range.mpr hi))
    rw [hm i hi]
    exact hs
  have hExactTail :
    (let X := nextWidth T 58
     let E := nextColumns g X
     let N := nextWidth g X
     carry E N = 0 ∧
       carry (nextColumns E N) N = 0 ∧
       carry (nextColumns (nextColumns E N) N) N = 0 ∧
       (∀ i, i < N → nextColumns (nextColumns (nextColumns E N) N) N i ≤ 9) ∧
       E (22+1) = 8 ∧ E (22+2) = 9 ∧
       (∀ i, 22+2 ≤ i → i < 29 → E i = 9) ∧ E 29 = 10) := by
    dsimp only
    simp only [hTG.2.1, hGE.2.1]
    exact ⟨hEH.1, hHK.1, hKM.1, hsmall,
      (he 23 (by decide)).trans hs10, (he 24 (by decide)).trans hs11,
      hcollar, (he 29 (by decide)).trans hs12⟩
  exact ⟨canonical_rows,
    represented_rows,
    admissible_rows,
    physical_edges,
    numeric_steps,
    numeric_reached,
    hmods,
    hrowmods,
    hvalues,
    checked_sequences.1,
    checked_sequences.2.1,
    checked_sequences.2.2,
    by rfl,
    hSR.1,
    hSR.2.1,
    hSR.2.2,
    hRQ.1,
    hRQ.2.1,
    hRQ.2.2,
    hQA.1,
    hQA.2.1,
    hQA.2.2,
    hAB.1,
    hAB.2.1,
    hAB.2.2,
    hBP.1,
    hBP.2.1,
    hBP.2.2,
    hPT.1,
    hPT.2.1,
    hp0,
    hp1,
    hp2,
    hp3,
    hp4,
    hp5,
    hp6,
    hp7,
    hp8,
    hp9,
    hp10,
    hp11,
    hh0,
    hh1,
    hh2,
    hh3,
    hh4,
    hh5,
    hh6,
    hh7,
    hh8,
    hh9,
    hh10,
    hh11,
    hh12,
    hh13,
    hh14,
    hh15,
    hh16,
    hh17,
    hh18,
    hh19,
    hTG.1,
    hTG.2.1,
    hGE.1,
    hGE.2.1,
    hEH.1,
    hEH.2.1,
    hHK.1,
    hHK.2.1,
    hKM.1,
    hKM.2.1,
    (hT 0 (by decide)).trans hs0,
    (hT 1 (by decide)).trans hs1,
    (hT 2 (by decide)).trans hs2,
    hprefix,
    (hT 22 (by decide)).trans hs3,
    (hT 23 (by decide)).trans hs4,
    (hT 24 (by decide)).trans hs5,
    (hT 25 (by decide)).trans hs6,
    (hT 26 (by decide)).trans hs7,
    (hT 27 (by decide)).trans hs8,
    (hT 28 (by decide)).trans hs9,
    (he 23 (by decide)).trans hs10,
    (he 24 (by decide)).trans hs11,
    hcollar,
    (he 29 (by decide)).trans hs12,
    (hh 29 (by decide)).trans hs13,
    (hk 29 (by decide)).trans hs14,
    (hm 29 (by decide)).trans hs15,
    hsmall,
    hT,
    hg,
    he,
    hh,
    hk,
    hm,
    by decide,
    by decide,
    by decide,
    by decide,
    hExactTail⟩

#print axioms six_row_growing_residual_history_control

end P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenSixRowGrowingControl
