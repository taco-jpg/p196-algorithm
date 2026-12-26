import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
A complete finite third-growth control for the guarded p3-nine residual110 branch.
Fourteen canonical numbers, thirteen full reverse-add edges, j=19, v=26.
The first palindrome from this arbitrary seed occurs at time14.
No occurrence in the orbit of196 is asserted; this is not a counterexample to P196.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenThirdGrowthNineteenControl

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option synthInstance.maxSize 8192

def controlRow (t i : Nat) : Nat :=
  match t with
  | 0 => (#[10, 5, 0, 9, 0, 9, 5, 6, 7, 7, 2, 3, 16, 9, 0, 5, 4, 18, 9, 9, 4, 5, 2, 1, 0, 0, 1, 2, 5, 4, 9, 9, 18, 4, 5, 0, 9, 16, 3, 2, 7, 7, 6, 5, 9, 0, 9, 0, 5, 10] : Array Nat).getD i 0
  | 1 => (#[1, 6, 5, 9, 9, 9, 14, 11, 13, 14, 9, 5, 10, 6, 10, 5, 9, 13, 8, 9, 14, 9, 7, 3, 1, 0, 1, 3, 7, 9, 14, 9, 8, 13, 9, 5, 10, 6, 10, 5, 9, 14, 13, 11, 14, 9, 9, 9, 5, 6, 1] : Array Nat).getD i 0
  | 2 => (#[2, 12, 11, 9, 9, 9, 9, 4, 8, 9, 9, 12, 0, 14, 0, 12, 9, 6, 18, 9, 8, 9, 15, 6, 2, 0, 2, 6, 15, 9, 8, 9, 18, 6, 9, 12, 0, 14, 0, 12, 9, 9, 8, 4, 9, 9, 9, 9, 11, 12, 2] : Array Nat).getD i 0
  | 3 => (#[5, 5, 3, 9, 9, 9, 9, 9, 17, 9, 9, 4, 2, 8, 2, 4, 9, 14, 16, 9, 18, 9, 10, 13, 4, 0, 4, 13, 10, 9, 18, 9, 16, 14, 9, 4, 2, 8, 2, 4, 9, 9, 17, 9, 9, 9, 9, 9, 3, 5, 5] : Array Nat).getD i 0
  | 4 => (#[10, 10, 7, 9, 9, 9, 9, 9, 14, 9, 9, 9, 4, 16, 4, 9, 9, 9, 14, 0, 18, 0, 2, 7, 9, 0, 9, 7, 2, 0, 18, 0, 14, 9, 9, 9, 4, 16, 4, 9, 9, 9, 14, 9, 9, 9, 9, 9, 7, 10, 10] : Array Nat).getD i 0
  | 5 => (#[1, 2, 8, 17, 9, 9, 9, 9, 4, 4, 9, 9, 14, 11, 11, 14, 9, 9, 4, 5, 9, 9, 2, 9, 16, 9, 9, 16, 9, 2, 9, 9, 5, 4, 9, 9, 14, 11, 11, 14, 9, 9, 4, 4, 9, 9, 9, 9, 17, 8, 2, 1] : Array Nat).getD i 0
  | 6 => (#[2, 4, 17, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 4, 9, 9, 9, 9, 10, 18, 18, 5, 9, 13, 0, 0, 13, 9, 5, 18, 18, 10, 9, 9, 9, 9, 4, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 14, 17, 4, 2] : Array Nat).getD i 0
  | 7 => (#[4, 9, 15, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 18, 17, 12, 9, 6, 1, 1, 6, 9, 12, 17, 18, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 15, 9, 4] : Array Nat).getD i 0
  | 8 => (#[9, 9, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 17, 16, 5, 9, 13, 2, 2, 13, 9, 5, 16, 17, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 9, 9] : Array Nat).getD i 0
  | 9 => (#[10, 9, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 14, 12, 15, 12, 15, 3, 6, 4, 6, 3, 15, 12, 15, 12, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9, 10] : Array Nat).getD i 0
  | 10 => (#[1, 0, 10, 0, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 8, 9, 9, 9, 9, 9, 10, 10, 9, 9, 9, 9, 9, 8, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 0, 10, 0, 1] : Array Nat).getD i 0
  | 11 => (#[2, 1, 0, 2, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 17, 9, 9, 9, 9, 9, 1, 1, 9, 9, 9, 9, 9, 17, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 2, 0, 1, 2] : Array Nat).getD i 0
  | 12 => (#[4, 2, 0, 4, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 14, 9, 9, 9, 9, 9, 3, 3, 9, 9, 9, 9, 9, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 4, 0, 2, 4] : Array Nat).getD i 0
  | 13 => (#[8, 4, 0, 8, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 9, 9, 9, 9, 9, 7, 7, 9, 9, 9, 9, 9, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3, 8, 0, 4, 8] : Array Nat).getD i 0
  | _ => 0

def controlWidth (t : Nat) : Nat :=
  (#[50, 51, 51, 51, 51, 52, 52, 52, 52, 53, 54, 54, 54, 54] : Array Nat).getD t 0

def controlClock (t : Nat) : Nat :=
  (#[1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0] : Array Nat).getD t 0

def controlDigit (t i : Nat) : Nat :=
  match t with
  | 0 => (#[5, 5, 0, 9, 0, 9, 5, 6, 7, 7, 2, 3, 9, 9, 0, 5, 4, 9, 9, 9, 4, 5, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5] : Array Nat).getD i 0
  | 1 => (#[0, 6, 0, 9, 0, 9, 5, 6, 7, 7, 2, 3, 6, 0, 1, 5, 4, 8, 0, 0, 5, 5, 2, 1, 0, 0, 1, 2, 5, 4, 9, 9, 8, 5, 5, 0, 9, 6, 4, 2, 7, 7, 6, 5, 9, 0, 9, 0, 5, 0, 1] : Array Nat).getD i 0
  | 2 => (#[1, 6, 5, 9, 9, 9, 4, 2, 4, 5, 0, 6, 0, 7, 0, 6, 9, 3, 9, 9, 4, 0, 8, 3, 1, 0, 1, 3, 7, 9, 4, 0, 9, 3, 0, 6, 0, 7, 0, 6, 9, 4, 4, 2, 5, 0, 0, 0, 6, 6, 1] : Array Nat).getD i 0
  | 3 => (#[2, 2, 2, 0, 0, 0, 0, 5, 8, 9, 9, 2, 1, 4, 1, 2, 0, 7, 8, 0, 9, 9, 5, 7, 2, 0, 2, 6, 5, 0, 9, 9, 8, 7, 9, 2, 1, 4, 1, 2, 0, 0, 9, 4, 9, 9, 9, 9, 1, 3, 3] : Array Nat).getD i 0
  | 4 => (#[5, 5, 3, 9, 9, 9, 9, 9, 7, 0, 0, 5, 2, 8, 2, 4, 9, 4, 7, 0, 9, 0, 1, 4, 5, 0, 4, 3, 1, 0, 9, 0, 7, 5, 0, 5, 2, 8, 2, 4, 9, 9, 7, 0, 0, 0, 0, 0, 4, 5, 5] : Array Nat).getD i 0
  | 5 => (#[0, 1, 8, 9, 9, 9, 9, 9, 4, 0, 0, 0, 5, 6, 5, 9, 9, 9, 4, 1, 8, 1, 2, 7, 9, 0, 9, 7, 2, 0, 8, 1, 4, 0, 0, 0, 5, 6, 5, 9, 9, 9, 4, 0, 0, 0, 0, 0, 8, 0, 1, 1] : Array Nat).getD i 0
  | 6 => (#[1, 2, 8, 7, 0, 0, 0, 0, 5, 4, 9, 9, 4, 2, 2, 5, 0, 0, 5, 5, 9, 9, 2, 9, 6, 0, 0, 7, 0, 3, 9, 9, 5, 4, 9, 9, 4, 2, 2, 5, 0, 0, 5, 4, 9, 9, 9, 9, 7, 9, 2, 1] : Array Nat).getD i 0
  | 7 => (#[2, 4, 7, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 9, 9, 9, 9, 0, 9, 9, 6, 9, 3, 1, 0, 3, 0, 6, 8, 9, 1, 0, 0, 0, 0, 5, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 8, 5, 2] : Array Nat).getD i 0
  | 8 => (#[4, 9, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 8, 8, 3, 0, 7, 1, 1, 6, 9, 2, 8, 9, 2, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 5, 0, 5] : Array Nat).getD i 0
  | 9 => (#[9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 7, 7, 6, 9, 3, 3, 2, 3, 0, 6, 6, 8, 5, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 1] : Array Nat).getD i 0
  | 10 => (#[0, 0, 1, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 3, 6, 3, 6, 4, 6, 4, 6, 3, 5, 3, 6, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 9, 0, 1] : Array Nat).getD i 0
  | 11 => (#[1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 8, 9, 9, 9, 9, 9, 0, 1, 0, 0, 0, 0, 0, 9, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 1, 0, 1, 1] : Array Nat).getD i 0
  | 12 => (#[2, 1, 0, 2, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 7, 0, 0, 0, 0, 0, 2, 1, 9, 9, 9, 9, 9, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 2] : Array Nat).getD i 0
  | 13 => (#[4, 2, 0, 4, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 0, 0, 0, 0, 0, 4, 3, 9, 9, 9, 9, 9, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 2, 4] : Array Nat).getD i 0
  | _ => 0

def controlNumber (t : Nat) : Nat :=
  match t with
  | 0 => 50000000000070000900000000125499945099327765909055
  | 1 => 105090956772469055899452100125500845106327765909060
  | 2 => 166000524496070603904973101380499396070605424999561
  | 3 => 331999949002141297899056202759908702141299850000222
  | 4 => 554000007994282505709013405410907494282500799999355
  | 5 => 1108000004999565000418027909721814999565000499999810
  | 6 => 1297999945005224994599307006929955005224994500007821
  | 7 => 2584999999999450000198603013969909999450000000005742
  | 8 => 5059999999999999999298296117038820000000000000000594
  | 9 => 10009999999999999999586603233967750000000000000000099
  | 10 => 109010000000000000005363536464636349999999999999990100
  | 11 => 110109999999999999949000001099999850000000000000001001
  | 12 => 210210000000000000007999991200000799999999999999902012
  | 13 => 420420000000000000004999993400000499999999999999914024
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
    carry p 51 = 1 ∧
    carry p 50 = 1 ∧
    carry p 49 = 0 ∧
    carry p 48 = 0 := by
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
    carry u 46 = 0 ∧
    carry t 4 = 0 ∧
    carry t 47 = 1 ∧
    carry s 4 = 1 ∧
    carry s 47 = 0 ∧
    carry r 4 = 0 ∧
    carry r 47 = 1 ∧
    carry q 4 = 0 ∧
    carry q 47 = 1 ∧
    carry a 4 = 1 ∧
    carry a 48 = 0 ∧
    carry b 4 = 1 ∧
    carry b 48 = 0 := by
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
    controlRow 8 19 = 4 ∧
    controlRow 8 20 = 17 ∧
    controlRow 8 21 = 16 ∧
    controlRow 8 22 = 5 ∧
    controlRow 8 23 = 9 ∧
    controlRow 8 24 = 13 ∧
    controlRow 8 25 = 2 ∧
    controlRow 10 20 = 8 ∧
    controlRow 10 21 = 9 ∧
    controlRow 10 26 = 10 ∧
    controlRow 11 26 = 1 ∧
    controlRow 12 26 = 3 ∧
    controlRow 13 26 = 7 := by
  decide

private theorem checked_target_collar :
    (List.range 19).all
      (fun i => decide (3 ≤ i → controlRow 8 i = 9)) = true := by
  decide

private theorem checked_f8_collar :
    (List.range 26).all
      (fun i => decide (21 ≤ i → controlRow 10 i = 9)) = true := by
  decide

private theorem checked_final_small :
    (List.range 54).all (fun i => decide (controlRow 13 i ≤ 9)) = true := by
  decide

private theorem checked_sequences :
    (List.range 14).map controlWidth = [50, 51, 51, 51, 51, 52, 52, 52, 52, 53, 54, 54, 54, 54] ∧
    (List.range 14).map controlClock = [1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0] ∧
    (List.range 14).map controlNumber =
      [50000000000070000900000000125499945099327765909055, 105090956772469055899452100125500845106327765909060, 166000524496070603904973101380499396070605424999561, 331999949002141297899056202759908702141299850000222, 554000007994282505709013405410907494282500799999355, 1108000004999565000418027909721814999565000499999810, 1297999945005224994599307006929955005224994500007821, 2584999999999450000198603013969909999450000000005742, 5059999999999999999298296117038820000000000000000594, 10009999999999999999586603233967750000000000000000099, 109010000000000000005363536464636349999999999999990100, 110109999999999999949000001099999850000000000000001001, 210210000000000000007999991200000799999999999999902012, 420420000000000000004999993400000499999999999999914024] := by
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

/-- The single j19 guarded third-growth finite control, including its exact first-palindrome time. -/
theorem third_growth_nineteen_residual_history_control :
    let u := controlRow 0
    let t := controlRow 1
    let s := controlRow 2
    let r := controlRow 3
    let q := controlRow 4
    let a := controlRow 5
    let b := controlRow 6
    let p := controlRow 7
    let T := nextColumns p 52
    let g := nextColumns T 52
    let e := nextColumns g 53
    let h := nextColumns e 54
    let k := nextColumns h 54
    let m := nextColumns k 54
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
    (List.range 14).map controlWidth = [50, 51, 51, 51, 51, 52, 52, 52, 52, 53, 54, 54, 54, 54] ∧
    (List.range 14).map controlClock = [1, 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0] ∧
    (List.range 14).map controlNumber =
      [50000000000070000900000000125499945099327765909055, 105090956772469055899452100125500845106327765909060, 166000524496070603904973101380499396070605424999561, 331999949002141297899056202759908702141299850000222, 554000007994282505709013405410907494282500799999355, 1108000004999565000418027909721814999565000499999810, 1297999945005224994599307006929955005224994500007821, 2584999999999450000198603013969909999450000000005742, 5059999999999999999298296117038820000000000000000594, 10009999999999999999586603233967750000000000000000099, 109010000000000000005363536464636349999999999999990100, 110109999999999999949000001099999850000000000000001001, 210210000000000000007999991200000799999999999999902012, 420420000000000000004999993400000499999999999999914024] ∧
    controlNumber 0 = 50000000000070000900000000125499945099327765909055 ∧
    carry u 50 = 1 ∧
    nextWidth u 50 = 51 ∧
    (∀ i, i < 51 → nextColumns u 50 i = t i) ∧
    carry t 51 = 0 ∧
    nextWidth t 51 = 51 ∧
    (∀ i, i < 51 → nextColumns t 51 i = s i) ∧
    carry s 51 = 0 ∧
    nextWidth s 51 = 51 ∧
    (∀ i, i < 51 → nextColumns s 51 i = r i) ∧
    carry r 51 = 0 ∧
    nextWidth r 51 = 51 ∧
    (∀ i, i < 51 → nextColumns r 51 i = q i) ∧
    carry q 51 = 1 ∧
    nextWidth q 51 = 52 ∧
    (∀ i, i < 52 → nextColumns q 51 i = a i) ∧
    carry a 52 = 0 ∧
    nextWidth a 52 = 52 ∧
    (∀ i, i < 52 → nextColumns a 52 i = b i) ∧
    carry b 52 = 0 ∧
    nextWidth b 52 = 52 ∧
    (∀ i, i < 52 → nextColumns b 52 i = p i) ∧
    carry p 52 = 0 ∧
    nextWidth p 52 = 52 ∧
    p 0 = 4 ∧
    p 1 = 9 ∧
    p 2 = 15 ∧
    p 3 = 9 ∧
    carry p 1 = 0 ∧
    carry p 2 = 0 ∧
    carry p 3 = 1 ∧
    carry p 4 = 1 ∧
    carry p 51 = 1 ∧
    carry p 50 = 1 ∧
    carry p 49 = 0 ∧
    carry p 48 = 0 ∧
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
    carry u 46 = 0 ∧
    carry t 4 = 0 ∧
    carry t 47 = 1 ∧
    carry s 4 = 1 ∧
    carry s 47 = 0 ∧
    carry r 4 = 0 ∧
    carry r 47 = 1 ∧
    carry q 4 = 0 ∧
    carry q 47 = 1 ∧
    carry a 4 = 1 ∧
    carry a 48 = 0 ∧
    carry b 4 = 1 ∧
    carry b 48 = 0 ∧
    carry T 52 = 1 ∧
    nextWidth T 52 = 53 ∧
    carry g 53 = 1 ∧
    nextWidth g 53 = 54 ∧
    carry e 54 = 0 ∧
    nextWidth e 54 = 54 ∧
    carry h 54 = 0 ∧
    nextWidth h 54 = 54 ∧
    carry k 54 = 0 ∧
    nextWidth k 54 = 54 ∧
    carry m 54 = 0 ∧
    nextWidth m 54 = 54 ∧
    T 0 = 9 ∧
    T 1 = 9 ∧
    T 2 = 10 ∧
    (∀ i, 3 ≤ i → i < 19 → T i = 9) ∧
    T 19 = 4 ∧
    T 20 = 17 ∧
    T 21 = 16 ∧
    T 22 = 5 ∧
    T 23 = 9 ∧
    T 24 = 13 ∧
    T 25 = 2 ∧
    e 20 = 8 ∧
    e 21 = 9 ∧
    (∀ i, 21 ≤ i → i < 26 → e i = 9) ∧
    e 26 = 10 ∧
    h 26 = 1 ∧
    k 26 = 3 ∧
    m 26 = 7 ∧
    (∀ i, i < 54 → m i ≤ 9) ∧
    (∀ i, i < 52 → T i = controlRow 8 i) ∧
    (∀ i, i < 53 → g i = controlRow 9 i) ∧
    (∀ i, i < 54 → e i = controlRow 10 i) ∧
    (∀ i, i < 54 → h i = controlRow 11 i) ∧
    (∀ i, i < 54 → k i = controlRow 12 i) ∧
    (∀ i, i < 54 → m i = controlRow 13 i) ∧
    (14 : Nat) ≤ 19 ∧
    (52 : Nat) = 2*26 ∧
    (26 : Nat) = 19+7 ∧
    (52 : Nat) = 2*19+14 ∧
    (let X := nextWidth T 52
     let E := nextColumns g X
     let N := nextWidth g X
     carry E N = 0 ∧
       carry (nextColumns E N) N = 0 ∧
       carry (nextColumns (nextColumns E N) N) N = 0 ∧
       (∀ i, i < N → nextColumns (nextColumns (nextColumns E N) N) N i ≤ 9) ∧
       E (19+1) = 8 ∧ E (19+2) = 9 ∧
       (∀ i, 19+2 ≤ i → i < 26 → E i = 9) ∧ E 26 = 10) := by
  dsimp only
  let u := controlRow 0
  let t := controlRow 1
  let s := controlRow 2
  let r := controlRow 3
  let q := controlRow 4
  let a := controlRow 5
  let b := controlRow 6
  let p := controlRow 7
  let T := nextColumns p 52
  let g := nextColumns T 52
  let e := nextColumns g 53
  let h := nextColumns e 54
  let k := nextColumns h 54
  let m := nextColumns k 54
  have hUT := physical_edges 0 (by decide)
  have hTS := physical_edges 1 (by decide)
  have hSR := physical_edges 2 (by decide)
  have hRQ := physical_edges 3 (by decide)
  have hQA := physical_edges 4 (by decide)
  have hAB := physical_edges 5 (by decide)
  have hBP := physical_edges 6 (by decide)
  have hPT := physical_edges 7 (by decide)
  have hT : ∀ i, i < 52 → T i = controlRow 8 i := hPT.2.2
  have hTG := transfer_edge T (controlRow 8) (controlRow 9) 52 53 1 hT
    (physical_edges 8 (by decide))
  have hg : ∀ i, i < 53 → g i = controlRow 9 i := hTG.2.2
  have hGE := transfer_edge g (controlRow 9) (controlRow 10) 53 54 1 hg
    (physical_edges 9 (by decide))
  have he : ∀ i, i < 54 → e i = controlRow 10 i := hGE.2.2
  have hEH := transfer_edge e (controlRow 10) (controlRow 11) 54 54 0 he
    (physical_edges 10 (by decide))
  have hh : ∀ i, i < 54 → h i = controlRow 11 i := hEH.2.2
  have hHK := transfer_edge h (controlRow 11) (controlRow 12) 54 54 0 hh
    (physical_edges 11 (by decide))
  have hk : ∀ i, i < 54 → k i = controlRow 12 i := hHK.2.2
  have hKM := transfer_edge k (controlRow 12) (controlRow 13) 54 54 0 hk
    (physical_edges 12 (by decide))
  have hm : ∀ i, i < 54 → m i = controlRow 13 i := hKM.2.2
  have hm0 : carry (controlRow 13) 54 = 0 := checked_all_clocks ⟨13, by decide⟩
  have hmCarry : carry m 54 = 0 :=
    (carry_congr_upto m (controlRow 13) 54 hm 54 (Nat.le_refl 54)).trans hm0
  have hmWidth : nextWidth m 54 = 54 := by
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
  have hprefix : ∀ i, 3 ≤ i → i < 19 → T i = 9 := by
    intro i hlo hi
    have hs : 3 ≤ i → controlRow 8 i = 9 :=
      of_decide_eq_true
        ((List.all_eq_true.mp checked_target_collar) i (List.mem_range.mpr hi))
    exact (hT i (by omega)).trans (hs hlo)
  have hcollar : ∀ i, 21 ≤ i → i < 26 → e i = 9 := by
    intro i hlo hi
    have hs : 21 ≤ i → controlRow 10 i = 9 :=
      of_decide_eq_true
        ((List.all_eq_true.mp checked_f8_collar) i (List.mem_range.mpr hi))
    exact (he i (by omega)).trans (hs hlo)
  have hsmall : ∀ i, i < 54 → m i ≤ 9 := by
    intro i hi
    have hs : controlRow 13 i ≤ 9 :=
      of_decide_eq_true
        ((List.all_eq_true.mp checked_final_small) i (List.mem_range.mpr hi))
    rw [hm i hi]
    exact hs
  have hExactTail :
    (let X := nextWidth T 52
     let E := nextColumns g X
     let N := nextWidth g X
     carry E N = 0 ∧
       carry (nextColumns E N) N = 0 ∧
       carry (nextColumns (nextColumns E N) N) N = 0 ∧
       (∀ i, i < N → nextColumns (nextColumns (nextColumns E N) N) N i ≤ 9) ∧
       E (19+1) = 8 ∧ E (19+2) = 9 ∧
       (∀ i, 19+2 ≤ i → i < 26 → E i = 9) ∧ E 26 = 10) := by
    dsimp only
    simp only [hTG.2.1, hGE.2.1]
    exact ⟨hEH.1, hHK.1, hKM.1, hsmall,
      (he 20 (by decide)).trans hs10, (he 21 (by decide)).trans hs11,
      hcollar, (he 26 (by decide)).trans hs12⟩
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
    (hT 19 (by decide)).trans hs3,
    (hT 20 (by decide)).trans hs4,
    (hT 21 (by decide)).trans hs5,
    (hT 22 (by decide)).trans hs6,
    (hT 23 (by decide)).trans hs7,
    (hT 24 (by decide)).trans hs8,
    (hT 25 (by decide)).trans hs9,
    (he 20 (by decide)).trans hs10,
    (he 21 (by decide)).trans hs11,
    hcollar,
    (he 26 (by decide)).trans hs12,
    (hh 26 (by decide)).trans hs13,
    (hk 26 (by decide)).trans hs14,
    (hm 26 (by decide)).trans hs15,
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

#print axioms third_growth_nineteen_residual_history_control

end P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenThirdGrowthNineteenControl
