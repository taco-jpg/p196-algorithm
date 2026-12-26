import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
A complete finite third-growth control for the guarded p3-nine residual110 branch.
Fourteen canonical numbers, thirteen full reverse-add edges, j=17, v=24.
The first palindrome from this arbitrary seed occurs at time14.
No occurrence in the orbit of196 is asserted; this is not a counterexample to P196.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenThirdGrowthControl

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option synthInstance.maxSize 8192

def controlRow (t i : Nat) : Nat :=
  match t with
  | 0 => (#[10, 5, 0, 9, 5, 6, 7, 7, 2, 3, 16, 9, 0, 5, 4, 18, 9, 9, 4, 5, 2, 1, 0, 0, 1, 2, 5, 4, 9, 9, 18, 4, 5, 0, 9, 16, 3, 2, 7, 7, 6, 5, 9, 0, 5, 10] : Array Nat).getD i 0
  | 1 => (#[1, 6, 5, 9, 14, 11, 13, 14, 9, 5, 10, 6, 10, 5, 9, 13, 8, 9, 14, 9, 7, 3, 1, 0, 1, 3, 7, 9, 14, 9, 8, 13, 9, 5, 10, 6, 10, 5, 9, 14, 13, 11, 14, 9, 5, 6, 1] : Array Nat).getD i 0
  | 2 => (#[2, 12, 11, 9, 9, 4, 8, 9, 9, 12, 0, 14, 0, 12, 9, 6, 18, 9, 8, 9, 15, 6, 2, 0, 2, 6, 15, 9, 8, 9, 18, 6, 9, 12, 0, 14, 0, 12, 9, 9, 8, 4, 9, 9, 11, 12, 2] : Array Nat).getD i 0
  | 3 => (#[5, 5, 3, 9, 9, 9, 17, 9, 9, 4, 2, 8, 2, 4, 9, 14, 16, 9, 18, 9, 10, 13, 4, 0, 4, 13, 10, 9, 18, 9, 16, 14, 9, 4, 2, 8, 2, 4, 9, 9, 17, 9, 9, 9, 3, 5, 5] : Array Nat).getD i 0
  | 4 => (#[10, 10, 7, 9, 9, 9, 14, 9, 9, 9, 4, 16, 4, 9, 9, 9, 14, 0, 18, 0, 2, 7, 9, 0, 9, 7, 2, 0, 18, 0, 14, 9, 9, 9, 4, 16, 4, 9, 9, 9, 14, 9, 9, 9, 7, 10, 10] : Array Nat).getD i 0
  | 5 => (#[1, 2, 8, 17, 9, 9, 4, 4, 9, 9, 14, 11, 11, 14, 9, 9, 4, 5, 9, 9, 2, 9, 16, 9, 9, 16, 9, 2, 9, 9, 5, 4, 9, 9, 14, 11, 11, 14, 9, 9, 4, 4, 9, 9, 17, 8, 2, 1] : Array Nat).getD i 0
  | 6 => (#[2, 4, 17, 14, 9, 9, 9, 9, 9, 9, 9, 4, 4, 9, 9, 9, 9, 10, 18, 18, 5, 9, 13, 0, 0, 13, 9, 5, 18, 18, 10, 9, 9, 9, 9, 4, 4, 9, 9, 9, 9, 9, 9, 9, 14, 17, 4, 2] : Array Nat).getD i 0
  | 7 => (#[4, 9, 15, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 18, 17, 12, 9, 6, 1, 1, 6, 9, 12, 17, 18, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 15, 9, 4] : Array Nat).getD i 0
  | 8 => (#[9, 9, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 17, 16, 5, 9, 13, 2, 2, 13, 9, 5, 16, 17, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 9, 9] : Array Nat).getD i 0
  | 9 => (#[10, 9, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 14, 12, 15, 12, 15, 3, 6, 4, 6, 3, 15, 12, 15, 12, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9, 10] : Array Nat).getD i 0
  | 10 => (#[1, 0, 10, 0, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 8, 9, 9, 9, 9, 9, 10, 10, 9, 9, 9, 9, 9, 8, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 0, 10, 0, 1] : Array Nat).getD i 0
  | 11 => (#[2, 1, 0, 2, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 17, 9, 9, 9, 9, 9, 1, 1, 9, 9, 9, 9, 9, 17, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 2, 0, 1, 2] : Array Nat).getD i 0
  | 12 => (#[4, 2, 0, 4, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 14, 9, 9, 9, 9, 9, 3, 3, 9, 9, 9, 9, 9, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 4, 0, 2, 4] : Array Nat).getD i 0
  | 13 => (#[8, 4, 0, 8, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 9, 9, 9, 9, 9, 7, 7, 9, 9, 9, 9, 9, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3, 8, 0, 4, 8] : Array Nat).getD i 0
  | _ => 0

def controlWidth (t : Nat) : Nat :=
  (#[46, 47, 47, 47, 47, 48, 48, 48, 48, 49, 50, 50, 50, 50] : Array Nat).getD t 0

def controlClock (t : Nat) : Nat :=
  (#[1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0] : Array Nat).getD t 0

def controlDigit (t i : Nat) : Nat :=
  match t with
  | 0 => (#[6, 5, 0, 9, 5, 6, 7, 7, 2, 3, 9, 9, 0, 5, 4, 9, 9, 9, 4, 5, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4] : Array Nat).getD i 0
  | 1 => (#[0, 6, 0, 9, 5, 6, 7, 7, 2, 3, 6, 0, 1, 5, 4, 8, 0, 0, 5, 5, 2, 1, 0, 0, 1, 2, 5, 4, 9, 9, 8, 5, 5, 0, 9, 6, 4, 2, 7, 7, 6, 5, 9, 0, 5, 0, 1] : Array Nat).getD i 0
  | 2 => (#[1, 6, 5, 9, 4, 2, 4, 5, 0, 6, 0, 7, 0, 6, 9, 3, 9, 9, 4, 0, 8, 3, 1, 0, 1, 3, 7, 9, 4, 0, 9, 3, 0, 6, 0, 7, 0, 6, 9, 4, 4, 2, 5, 0, 6, 6, 1] : Array Nat).getD i 0
  | 3 => (#[2, 2, 2, 0, 0, 5, 8, 9, 9, 2, 1, 4, 1, 2, 0, 7, 8, 0, 9, 9, 5, 7, 2, 0, 2, 6, 5, 0, 9, 9, 8, 7, 9, 2, 1, 4, 1, 2, 0, 0, 9, 4, 9, 9, 1, 3, 3] : Array Nat).getD i 0
  | 4 => (#[5, 5, 3, 9, 9, 9, 7, 0, 0, 5, 2, 8, 2, 4, 9, 4, 7, 0, 9, 0, 1, 4, 5, 0, 4, 3, 1, 0, 9, 0, 7, 5, 0, 5, 2, 8, 2, 4, 9, 9, 7, 0, 0, 0, 4, 5, 5] : Array Nat).getD i 0
  | 5 => (#[0, 1, 8, 9, 9, 9, 4, 0, 0, 0, 5, 6, 5, 9, 9, 9, 4, 1, 8, 1, 2, 7, 9, 0, 9, 7, 2, 0, 8, 1, 4, 0, 0, 0, 5, 6, 5, 9, 9, 9, 4, 0, 0, 0, 8, 0, 1, 1] : Array Nat).getD i 0
  | 6 => (#[1, 2, 8, 7, 0, 0, 5, 4, 9, 9, 4, 2, 2, 5, 0, 0, 5, 5, 9, 9, 2, 9, 6, 0, 0, 7, 0, 3, 9, 9, 5, 4, 9, 9, 4, 2, 2, 5, 0, 0, 5, 4, 9, 9, 7, 9, 2, 1] : Array Nat).getD i 0
  | 7 => (#[2, 4, 7, 5, 0, 0, 0, 0, 0, 0, 0, 5, 4, 9, 9, 9, 9, 0, 9, 9, 6, 9, 3, 1, 0, 3, 0, 6, 8, 9, 1, 0, 0, 0, 0, 5, 4, 9, 9, 9, 9, 9, 9, 9, 4, 8, 5, 2] : Array Nat).getD i 0
  | 8 => (#[4, 9, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 8, 8, 3, 0, 7, 1, 1, 6, 9, 2, 8, 9, 2, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5, 0, 5] : Array Nat).getD i 0
  | 9 => (#[9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 7, 7, 6, 9, 3, 3, 2, 3, 0, 6, 6, 8, 5, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 1] : Array Nat).getD i 0
  | 10 => (#[0, 0, 1, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 3, 6, 3, 6, 4, 6, 4, 6, 3, 5, 3, 6, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 9, 0, 1] : Array Nat).getD i 0
  | 11 => (#[1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 8, 9, 9, 9, 9, 9, 0, 1, 0, 0, 0, 0, 0, 9, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 1, 0, 1, 1] : Array Nat).getD i 0
  | 12 => (#[2, 1, 0, 2, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 7, 0, 0, 0, 0, 0, 2, 1, 9, 9, 9, 9, 9, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 2] : Array Nat).getD i 0
  | 13 => (#[4, 2, 0, 4, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 0, 0, 0, 0, 0, 4, 3, 9, 9, 9, 9, 9, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 2, 4] : Array Nat).getD i 0
  | _ => 0

def controlNumber (t : Nat) : Nat :=
  match t with
  | 0 => 4000000000700009000000001254999450993277659056
  | 1 => 10509567724690558994521001255008451063277659060
  | 2 => 16605244960706039049731013804993960706054249561
  | 3 => 33199490021412978990562027599087021412998500222
  | 4 => 55400079942825057090134054109074942825007999355
  | 5 => 110800049995650004180279097218149995650004999810
  | 6 => 129799450052249945993070069299550052249945007821
  | 7 => 258499999994500001986030139699099994500000005742
  | 8 => 505999999999999992982961170388200000000000000594
  | 9 => 1000999999999999995866032339677500000000000000099
  | 10 => 10901000000000000053635364646363499999999999990100
  | 11 => 11010999999999999490000010999998500000000000001001
  | 12 => 21021000000000000079999912000007999999999999902012
  | 13 => 42042000000000000049999934000004999999999999914024
  | _ => 0

private theorem checked_digit_cells :
    ∀ t : Fin 14,
      (List.range (controlWidth t.val)).all (fun i => decide
        (controlDigit t.val i ≤ 9 ∧
          columnSum (controlDigit t.val) (controlWidth t.val) i =
            controlRow t.val i)) = true := by
  decide

private theorem checked_canonical_scalars :
    ∀ t : Fin 14,
      0 < controlWidth t.val ∧
      0 < controlDigit t.val (controlWidth t.val-1) ∧
      DecimalDigits.value (controlDigit t.val) (controlWidth t.val) =
        controlNumber t.val ∧
      controlNumber t.val % 11 = 0 ∧
      ¬ 3 ∣ controlNumber t.val := by
  decide

private theorem checked_physical_edges :
    ∀ t : Fin 13,
      carry (controlRow t.val) (controlWidth t.val) = controlClock t.val ∧
      nextWidth (controlRow t.val) (controlWidth t.val) = controlWidth (t.val+1) ∧
      (List.range (controlWidth (t.val+1))).all (fun i => decide
        (nextColumns (controlRow t.val) (controlWidth t.val) i =
          controlRow (t.val+1) i)) = true := by
  decide

private theorem checked_values :
    ∀ t : Fin 13,
      DecimalDigits.value (controlRow t.val) (controlWidth t.val) =
        controlNumber (t.val+1) := by
  decide

private theorem checked_all_clocks :
    ∀ t : Fin 14,
      carry (controlRow t.val) (controlWidth t.val) = controlClock t.val := by
  decide

private theorem checked_no_palindromes :
    ∀ t : Fin 14, ¬ Palindrome (controlNumber t.val) := by
  decide

private theorem checked_final_palindrome :
    Palindrome (step (controlNumber 13)) := by
  decide

private theorem checked_current_profile :
    let p := controlRow 7
    p 0 = 4 ∧
    p 1 = 9 ∧
    p 2 = 15 ∧
    p 3 = 9 ∧
    carry p 1 = 0 ∧
    carry p 2 = 0 ∧
    carry p 3 = 1 ∧
    carry p 4 = 1 ∧
    carry p 47 = 1 ∧
    carry p 46 = 1 ∧
    carry p 45 = 0 ∧
    carry p 44 = 0 := by
  decide

private theorem checked_earlier_heads :
    let u := controlRow 0
    let t := controlRow 1
    let s := controlRow 2
    let r := controlRow 3
    let q := controlRow 4
    let a := controlRow 5
    let b := controlRow 6
    u 0 = 10 ∧
    u 1 = 5 ∧
    u 2 = 0 ∧
    u 3 = 9 ∧
    t 0 = 1 ∧
    t 1 = 6 ∧
    t 2 = 5 ∧
    t 3 = 9 ∧
    s 0 = 2 ∧
    s 1 = 12 ∧
    s 2 = 11 ∧
    s 3 = 9 ∧
    r 0 = 5 ∧
    r 1 = 5 ∧
    r 2 = 3 ∧
    r 3 = 9 ∧
    q 0 = 10 ∧
    q 1 = 10 ∧
    q 2 = 7 ∧
    q 3 = 9 ∧
    a 0 = 1 ∧
    a 1 = 2 ∧
    a 2 = 8 ∧
    a 3 = 17 ∧
    b 0 = 2 ∧
    b 1 = 4 ∧
    b 2 = 17 ∧
    b 3 = 14 := by
  decide

private theorem checked_entry_ports :
    let u := controlRow 0
    let t := controlRow 1
    let s := controlRow 2
    let r := controlRow 3
    let q := controlRow 4
    let a := controlRow 5
    let b := controlRow 6
    carry u 4 = 0 ∧
    carry u 42 = 0 ∧
    carry t 4 = 0 ∧
    carry t 43 = 1 ∧
    carry s 4 = 1 ∧
    carry s 43 = 0 ∧
    carry r 4 = 0 ∧
    carry r 43 = 1 ∧
    carry q 4 = 0 ∧
    carry q 43 = 1 ∧
    carry a 4 = 1 ∧
    carry a 44 = 0 ∧
    carry b 4 = 1 ∧
    carry b 44 = 0 := by
  decide

private theorem checked_row_moduli :
    ∀ t : Fin 14,
      DecimalDigits.value (controlRow t.val) (controlWidth t.val) % 11 = 0 ∧
      ¬ 3 ∣ DecimalDigits.value (controlRow t.val) (controlWidth t.val) := by
  decide

private theorem checked_target_scalars :
    controlRow 8 0 = 9 ∧
    controlRow 8 1 = 9 ∧
    controlRow 8 2 = 10 ∧
    controlRow 8 17 = 4 ∧
    controlRow 8 18 = 17 ∧
    controlRow 8 19 = 16 ∧
    controlRow 8 20 = 5 ∧
    controlRow 8 21 = 9 ∧
    controlRow 8 22 = 13 ∧
    controlRow 8 23 = 2 ∧
    controlRow 10 18 = 8 ∧
    controlRow 10 19 = 9 ∧
    controlRow 10 24 = 10 ∧
    controlRow 11 24 = 1 ∧
    controlRow 12 24 = 3 ∧
    controlRow 13 24 = 7 := by
  decide

private theorem checked_target_collar :
    (List.range 17).all
      (fun i => decide (3 ≤ i → controlRow 8 i = 9)) = true := by
  decide

private theorem checked_f8_collar :
    (List.range 24).all
      (fun i => decide (19 ≤ i → controlRow 10 i = 9)) = true := by
  decide

private theorem checked_final_small :
    (List.range 50).all (fun i => decide (controlRow 13 i ≤ 9)) = true := by
  decide

private theorem checked_sequences :
    (List.range 14).map controlWidth = [46, 47, 47, 47, 47, 48, 48, 48, 48, 49, 50, 50, 50, 50] ∧
    (List.range 14).map controlClock = [1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0] ∧
    (List.range 14).map controlNumber =
      [4000000000700009000000001254999450993277659056, 10509567724690558994521001255008451063277659060, 16605244960706039049731013804993960706054249561, 33199490021412978990562027599087021412998500222, 55400079942825057090134054109074942825007999355, 110800049995650004180279097218149995650004999810, 129799450052249945993070069299550052249945007821, 258499999994500001986030139699099994500000005742, 505999999999999992982961170388200000000000000594, 1000999999999999995866032339677500000000000000099, 10901000000000000053635364646363499999999999990100, 11010999999999999490000010999998500000000000001001, 21021000000000000079999912000007999999999999902012, 42042000000000000049999934000004999999999999914024] := by
  decide

private theorem digit_cells
    (t : Nat) (ht : t < 14) (i : Nat)
    (hi : i < controlWidth t) :
    controlDigit t i ≤ 9 ∧
      columnSum (controlDigit t) (controlWidth t) i = controlRow t i := by
  exact of_decide_eq_true
    ((List.all_eq_true.mp (checked_digit_cells ⟨t, ht⟩))
      i (List.mem_range.mpr hi))

private theorem canonical_rows (t : Nat) (ht : t < 14) :
    Canonical (controlNumber t) (controlDigit t) (controlWidth t) := by
  have h := checked_canonical_scalars ⟨t, ht⟩
  exact ⟨h.1, fun i hi => (digit_cells t ht i hi).1,
    h.2.1, h.2.2.1⟩

private theorem represented_rows (t : Nat) (ht : t < 14) :
    ∀ i, i < controlWidth t →
      columnSum (controlDigit t) (controlWidth t) i = controlRow t i := by
  intro i hi
  exact (digit_cells t ht i hi).2

private theorem admissible_rows (t : Nat) (ht : t < 14) :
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

private theorem physical_edges (t : Nat) (ht : t < 13) :
    carry (controlRow t) (controlWidth t) = controlClock t ∧
    nextWidth (controlRow t) (controlWidth t) = controlWidth (t+1) ∧
    ∀ i, i < controlWidth (t+1) →
      nextColumns (controlRow t) (controlWidth t) i = controlRow (t+1) i := by
  exact finite_edge _ _ _ _ _ (checked_physical_edges ⟨t, ht⟩)

private theorem numeric_steps (t : Nat) (ht : t < 13) :
    step (controlNumber t) = controlNumber (t+1) := by
  exact (step_eq_word_value (controlNumber t) (controlDigit t)
    (controlRow t) (controlWidth t) (canonical_rows t (by omega))
    (represented_rows t (by omega))).trans (checked_values ⟨t, ht⟩)

private theorem numeric_reached :
    ∀ t, t < 14 → orbit (controlNumber 0) t = controlNumber t := by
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

/-- The complete guarded third-growth finite control, including its local first-palindrome time. -/
theorem third_growth_residual_history_control :
    let u := controlRow 0
    let t := controlRow 1
    let s := controlRow 2
    let r := controlRow 3
    let q := controlRow 4
    let a := controlRow 5
    let b := controlRow 6
    let p := controlRow 7
    let T := nextColumns p 48
    let g := nextColumns T 48
    let e := nextColumns g 49
    let h := nextColumns e 50
    let k := nextColumns h 50
    let m := nextColumns k 50
    (∀ t, t < 14 → Canonical (controlNumber t)
      (controlDigit t) (controlWidth t)) ∧
    (∀ t, t < 14 → ∀ i, i < controlWidth t →
      columnSum (controlDigit t) (controlWidth t) i = controlRow t i) ∧
    (∀ t, t < 14 → Admissible (controlWidth t) (controlRow t)) ∧
    (∀ t, t < 13 →
      carry (controlRow t) (controlWidth t) = controlClock t ∧
      nextWidth (controlRow t) (controlWidth t) = controlWidth (t+1) ∧
      ∀ i, i < controlWidth (t+1) →
        nextColumns (controlRow t) (controlWidth t) i = controlRow (t+1) i) ∧
    (∀ t, t < 13 → step (controlNumber t) = controlNumber (t+1)) ∧
    (∀ t, t < 14 → orbit (controlNumber 0) t = controlNumber t) ∧
    (∀ t, t < 14 → controlNumber t % 11 = 0 ∧ ¬ 3 ∣ controlNumber t) ∧
    (∀ t, t < 14 → DecimalDigits.value (controlRow t) (controlWidth t) % 11 = 0 ∧
      ¬ 3 ∣ DecimalDigits.value (controlRow t) (controlWidth t)) ∧
    (∀ t, t < 13 → DecimalDigits.value (controlRow t) (controlWidth t) =
      controlNumber (t+1)) ∧
    (∀ t, t < 14 → ¬ Palindrome (controlNumber t)) ∧
    Palindrome (step (controlNumber 13)) ∧
    (∀ t, t < 14 → ¬ Palindrome (orbit (controlNumber 0) t)) ∧
    Palindrome (orbit (controlNumber 0) 14) ∧
    (List.range 14).map controlWidth = [46, 47, 47, 47, 47, 48, 48, 48, 48, 49, 50, 50, 50, 50] ∧
    (List.range 14).map controlClock = [1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0] ∧
    (List.range 14).map controlNumber =
      [4000000000700009000000001254999450993277659056, 10509567724690558994521001255008451063277659060, 16605244960706039049731013804993960706054249561, 33199490021412978990562027599087021412998500222, 55400079942825057090134054109074942825007999355, 110800049995650004180279097218149995650004999810, 129799450052249945993070069299550052249945007821, 258499999994500001986030139699099994500000005742, 505999999999999992982961170388200000000000000594, 1000999999999999995866032339677500000000000000099, 10901000000000000053635364646363499999999999990100, 11010999999999999490000010999998500000000000001001, 21021000000000000079999912000007999999999999902012, 42042000000000000049999934000004999999999999914024] ∧
    controlNumber 0 = 4000000000700009000000001254999450993277659056 ∧
    carry u 46 = 1 ∧
    nextWidth u 46 = 47 ∧
    (∀ i, i < 47 → nextColumns u 46 i = t i) ∧
    carry t 47 = 0 ∧
    nextWidth t 47 = 47 ∧
    (∀ i, i < 47 → nextColumns t 47 i = s i) ∧
    carry s 47 = 0 ∧
    nextWidth s 47 = 47 ∧
    (∀ i, i < 47 → nextColumns s 47 i = r i) ∧
    carry r 47 = 0 ∧
    nextWidth r 47 = 47 ∧
    (∀ i, i < 47 → nextColumns r 47 i = q i) ∧
    carry q 47 = 1 ∧
    nextWidth q 47 = 48 ∧
    (∀ i, i < 48 → nextColumns q 47 i = a i) ∧
    carry a 48 = 0 ∧
    nextWidth a 48 = 48 ∧
    (∀ i, i < 48 → nextColumns a 48 i = b i) ∧
    carry b 48 = 0 ∧
    nextWidth b 48 = 48 ∧
    (∀ i, i < 48 → nextColumns b 48 i = p i) ∧
    carry p 48 = 0 ∧
    nextWidth p 48 = 48 ∧
    p 0 = 4 ∧
    p 1 = 9 ∧
    p 2 = 15 ∧
    p 3 = 9 ∧
    carry p 1 = 0 ∧
    carry p 2 = 0 ∧
    carry p 3 = 1 ∧
    carry p 4 = 1 ∧
    carry p 47 = 1 ∧
    carry p 46 = 1 ∧
    carry p 45 = 0 ∧
    carry p 44 = 0 ∧
    u 0 = 10 ∧
    u 1 = 5 ∧
    u 2 = 0 ∧
    u 3 = 9 ∧
    t 0 = 1 ∧
    t 1 = 6 ∧
    t 2 = 5 ∧
    t 3 = 9 ∧
    s 0 = 2 ∧
    s 1 = 12 ∧
    s 2 = 11 ∧
    s 3 = 9 ∧
    r 0 = 5 ∧
    r 1 = 5 ∧
    r 2 = 3 ∧
    r 3 = 9 ∧
    q 0 = 10 ∧
    q 1 = 10 ∧
    q 2 = 7 ∧
    q 3 = 9 ∧
    a 0 = 1 ∧
    a 1 = 2 ∧
    a 2 = 8 ∧
    a 3 = 17 ∧
    b 0 = 2 ∧
    b 1 = 4 ∧
    b 2 = 17 ∧
    b 3 = 14 ∧
    carry u 4 = 0 ∧
    carry u 42 = 0 ∧
    carry t 4 = 0 ∧
    carry t 43 = 1 ∧
    carry s 4 = 1 ∧
    carry s 43 = 0 ∧
    carry r 4 = 0 ∧
    carry r 43 = 1 ∧
    carry q 4 = 0 ∧
    carry q 43 = 1 ∧
    carry a 4 = 1 ∧
    carry a 44 = 0 ∧
    carry b 4 = 1 ∧
    carry b 44 = 0 ∧
    carry T 48 = 1 ∧
    nextWidth T 48 = 49 ∧
    carry g 49 = 1 ∧
    nextWidth g 49 = 50 ∧
    carry e 50 = 0 ∧
    nextWidth e 50 = 50 ∧
    carry h 50 = 0 ∧
    nextWidth h 50 = 50 ∧
    carry k 50 = 0 ∧
    nextWidth k 50 = 50 ∧
    carry m 50 = 0 ∧
    nextWidth m 50 = 50 ∧
    T 0 = 9 ∧
    T 1 = 9 ∧
    T 2 = 10 ∧
    (∀ i, 3 ≤ i → i < 17 → T i = 9) ∧
    T 17 = 4 ∧
    T 18 = 17 ∧
    T 19 = 16 ∧
    T 20 = 5 ∧
    T 21 = 9 ∧
    T 22 = 13 ∧
    T 23 = 2 ∧
    e 18 = 8 ∧
    e 19 = 9 ∧
    (∀ i, 19 ≤ i → i < 24 → e i = 9) ∧
    e 24 = 10 ∧
    h 24 = 1 ∧
    k 24 = 3 ∧
    m 24 = 7 ∧
    (∀ i, i < 50 → m i ≤ 9) ∧
    (∀ i, i < 48 → T i = controlRow 8 i) ∧
    (∀ i, i < 49 → g i = controlRow 9 i) ∧
    (∀ i, i < 50 → e i = controlRow 10 i) ∧
    (∀ i, i < 50 → h i = controlRow 11 i) ∧
    (∀ i, i < 50 → k i = controlRow 12 i) ∧
    (∀ i, i < 50 → m i = controlRow 13 i) ∧
    (14 : Nat) ≤ 17 ∧
    (48 : Nat) = 2*24 ∧
    (24 : Nat) = 17+7 ∧
    (48 : Nat) = 2*17+14 ∧
    (let X := nextWidth T 48
     let E := nextColumns g X
     let N := nextWidth g X
     carry E N = 0 ∧
       carry (nextColumns E N) N = 0 ∧
       carry (nextColumns (nextColumns E N) N) N = 0 ∧
       (∀ i, i < N → nextColumns (nextColumns (nextColumns E N) N) N i ≤ 9) ∧
       E (17+1) = 8 ∧ E (17+2) = 9 ∧
       (∀ i, 17+2 ≤ i → i < 24 → E i = 9) ∧ E 24 = 10) := by
  dsimp only
  let u := controlRow 0
  let t := controlRow 1
  let s := controlRow 2
  let r := controlRow 3
  let q := controlRow 4
  let a := controlRow 5
  let b := controlRow 6
  let p := controlRow 7
  let T := nextColumns p 48
  let g := nextColumns T 48
  let e := nextColumns g 49
  let h := nextColumns e 50
  let k := nextColumns h 50
  let m := nextColumns k 50
  have hUT := physical_edges 0 (by decide)
  have hTS := physical_edges 1 (by decide)
  have hSR := physical_edges 2 (by decide)
  have hRQ := physical_edges 3 (by decide)
  have hQA := physical_edges 4 (by decide)
  have hAB := physical_edges 5 (by decide)
  have hBP := physical_edges 6 (by decide)
  have hPT := physical_edges 7 (by decide)
  have hT : ∀ i, i < 48 → T i = controlRow 8 i := hPT.2.2
  have hTG := transfer_edge T (controlRow 8) (controlRow 9) 48 49 1 hT
    (physical_edges 8 (by decide))
  have hg : ∀ i, i < 49 → g i = controlRow 9 i := hTG.2.2
  have hGE := transfer_edge g (controlRow 9) (controlRow 10) 49 50 1 hg
    (physical_edges 9 (by decide))
  have he : ∀ i, i < 50 → e i = controlRow 10 i := hGE.2.2
  have hEH := transfer_edge e (controlRow 10) (controlRow 11) 50 50 0 he
    (physical_edges 10 (by decide))
  have hh : ∀ i, i < 50 → h i = controlRow 11 i := hEH.2.2
  have hHK := transfer_edge h (controlRow 11) (controlRow 12) 50 50 0 hh
    (physical_edges 11 (by decide))
  have hk : ∀ i, i < 50 → k i = controlRow 12 i := hHK.2.2
  have hKM := transfer_edge k (controlRow 12) (controlRow 13) 50 50 0 hk
    (physical_edges 12 (by decide))
  have hm : ∀ i, i < 50 → m i = controlRow 13 i := hKM.2.2
  have hm0 : carry (controlRow 13) 50 = 0 := checked_all_clocks ⟨13, by decide⟩
  have hmCarry : carry m 50 = 0 :=
    (carry_congr_upto m (controlRow 13) 50 hm 50 (Nat.le_refl 50)).trans hm0
  have hmWidth : nextWidth m 50 = 50 := by
    simp only [nextWidth, hmCarry, if_true]
  obtain ⟨hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11⟩ :=
    checked_current_profile
  obtain ⟨hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7, hh8, hh9, hh10, hh11, hh12, hh13, hh14, hh15, hh16, hh17, hh18, hh19, hh20, hh21, hh22, hh23, hh24, hh25, hh26, hh27⟩ :=
    checked_earlier_heads
  obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13⟩ :=
    checked_entry_ports
  obtain ⟨hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14, hs15⟩ :=
    checked_target_scalars
  have hmods : ∀ t, t < 14 →
      controlNumber t % 11 = 0 ∧ ¬ 3 ∣ controlNumber t := by
    intro t ht
    exact (checked_canonical_scalars ⟨t, ht⟩).2.2.2
  have hrowmods : ∀ t, t < 14 →
      DecimalDigits.value (controlRow t) (controlWidth t) % 11 = 0 ∧
      ¬ 3 ∣ DecimalDigits.value (controlRow t) (controlWidth t) := by
    intro t ht
    exact checked_row_moduli ⟨t, ht⟩
  have hvalues : ∀ t, t < 13 →
      DecimalDigits.value (controlRow t) (controlWidth t) = controlNumber (t+1) := by
    intro t ht
    exact checked_values ⟨t, ht⟩
  have hnotpal : ∀ t, t < 14 → ¬ Palindrome (controlNumber t) := by
    intro t ht
    exact checked_no_palindromes ⟨t, ht⟩
  have hfirst : ∀ t, t < 14 → ¬ Palindrome (orbit (controlNumber 0) t) := by
    intro t ht
    rw [numeric_reached t ht]
    exact hnotpal t ht
  have hlast : Palindrome (orbit (controlNumber 0) 14) := by
    change Palindrome (step (orbit (controlNumber 0) 13))
    rw [numeric_reached 13 (by decide)]
    exact checked_final_palindrome
  have hprefix : ∀ i, 3 ≤ i → i < 17 → T i = 9 := by
    intro i hlo hi
    have hs : 3 ≤ i → controlRow 8 i = 9 :=
      of_decide_eq_true
        ((List.all_eq_true.mp checked_target_collar) i (List.mem_range.mpr hi))
    exact (hT i (by omega)).trans (hs hlo)
  have hcollar : ∀ i, 19 ≤ i → i < 24 → e i = 9 := by
    intro i hlo hi
    have hs : 19 ≤ i → controlRow 10 i = 9 :=
      of_decide_eq_true
        ((List.all_eq_true.mp checked_f8_collar) i (List.mem_range.mpr hi))
    exact (he i (by omega)).trans (hs hlo)
  have hsmall : ∀ i, i < 50 → m i ≤ 9 := by
    intro i hi
    have hs : controlRow 13 i ≤ 9 :=
      of_decide_eq_true
        ((List.all_eq_true.mp checked_final_small) i (List.mem_range.mpr hi))
    rw [hm i hi]
    exact hs
  have hExactTail :
    (let X := nextWidth T 48
     let E := nextColumns g X
     let N := nextWidth g X
     carry E N = 0 ∧
       carry (nextColumns E N) N = 0 ∧
       carry (nextColumns (nextColumns E N) N) N = 0 ∧
       (∀ i, i < N → nextColumns (nextColumns (nextColumns E N) N) N i ≤ 9) ∧
       E (17+1) = 8 ∧ E (17+2) = 9 ∧
       (∀ i, 17+2 ≤ i → i < 24 → E i = 9) ∧ E 24 = 10) := by
    dsimp only
    simp only [hTG.2.1, hGE.2.1]
    exact ⟨hEH.1, hHK.1, hKM.1, hsmall,
      (he 18 (by decide)).trans hs10, (he 19 (by decide)).trans hs11,
      hcollar, (he 24 (by decide)).trans hs12⟩
  exact ⟨canonical_rows,
    represented_rows,
    admissible_rows,
    physical_edges,
    numeric_steps,
    numeric_reached,
    hmods,
    hrowmods,
    hvalues,
    hnotpal,
    checked_final_palindrome,
    hfirst,
    hlast,
    checked_sequences.1,
    checked_sequences.2.1,
    checked_sequences.2.2,
    by rfl,
    hUT.1,
    hUT.2.1,
    hUT.2.2,
    hTS.1,
    hTS.2.1,
    hTS.2.2,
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
    hh20,
    hh21,
    hh22,
    hh23,
    hh24,
    hh25,
    hh26,
    hh27,
    hc0,
    hc1,
    hc2,
    hc3,
    hc4,
    hc5,
    hc6,
    hc7,
    hc8,
    hc9,
    hc10,
    hc11,
    hc12,
    hc13,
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
    hmCarry,
    hmWidth,
    (hT 0 (by decide)).trans hs0,
    (hT 1 (by decide)).trans hs1,
    (hT 2 (by decide)).trans hs2,
    hprefix,
    (hT 17 (by decide)).trans hs3,
    (hT 18 (by decide)).trans hs4,
    (hT 19 (by decide)).trans hs5,
    (hT 20 (by decide)).trans hs6,
    (hT 21 (by decide)).trans hs7,
    (hT 22 (by decide)).trans hs8,
    (hT 23 (by decide)).trans hs9,
    (he 18 (by decide)).trans hs10,
    (he 19 (by decide)).trans hs11,
    hcollar,
    (he 24 (by decide)).trans hs12,
    (hh 24 (by decide)).trans hs13,
    (hk 24 (by decide)).trans hs14,
    (hm 24 (by decide)).trans hs15,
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

#print axioms third_growth_residual_history_control

end P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenThirdGrowthControl
