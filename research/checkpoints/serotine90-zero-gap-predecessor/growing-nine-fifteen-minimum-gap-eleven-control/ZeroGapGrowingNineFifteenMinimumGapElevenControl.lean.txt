import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_NATIVE_PENDING.
One complete finite control for the surviving coefficient9/15 minimum-gap
F8 branch, with actual NG/G/NG ancestry. Canonical numerals and weighted
pair-row values are kept separate; both are divisible by11 and nondivisible
by3. The explicit seed is not196. No actual196 membership, first-hit
condition or general insertion theorem is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineFifteenMinimumGapElevenControl

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option synthInstance.maxSize 8192

def controlRow (t i : Nat) : Nat :=
  match t with
  | 0 => (#[6, 12, 14, 6, 9, 9, 12, 4, 4, 17, 4, 4, 12, 4, 4, 17, 4, 4, 12, 4, 4, 17, 4, 4, 12, 4, 4, 17, 4, 4, 12, 4, 4, 17, 4, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 14, 10, 12, 10, 9, 14, 3, 6, 3, 14, 9, 10, 12, 10, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 4, 17, 4, 4, 12, 4, 4, 17, 4, 4, 12, 4, 4, 17, 4, 4, 12, 4, 4, 17, 4, 4, 12, 4, 4, 17, 4, 4, 12, 9, 9, 6, 14, 12, 6] : Array Nat).getD i 0
  | 1 => (#[13, 5, 9, 14, 9, 9, 4, 9, 9, 14, 9, 9, 4, 9, 9, 14, 9, 9, 4, 9, 9, 14, 9, 9, 4, 9, 9, 14, 9, 9, 4, 9, 9, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2, 6, 2, 0, 9, 7, 12, 7, 9, 0, 2, 6, 2, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 14, 9, 9, 4, 9, 9, 14, 9, 9, 4, 9, 9, 14, 9, 9, 4, 9, 9, 14, 9, 9, 4, 9, 9, 14, 9, 9, 4, 9, 9, 14, 9, 5, 13] : Array Nat).getD i 0
  | 2 => (#[4, 9, 15, 4, 4, 9, 14, 14, 9, 4, 4, 9, 14, 14, 9, 4, 4, 9, 14, 14, 9, 4, 4, 9, 14, 14, 9, 4, 4, 9, 14, 14, 9, 4, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 12, 8, 8, 2, 9, 16, 10, 10, 16, 9, 2, 8, 8, 12, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 4, 9, 14, 14, 9, 4, 4, 9, 14, 14, 9, 4, 4, 9, 14, 14, 9, 4, 4, 9, 14, 14, 9, 4, 4, 9, 14, 14, 9, 4, 4, 15, 9, 4] : Array Nat).getD i 0
  | 3 => (#[9, 9, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 17, 16, 5, 9, 13, 2, 2, 13, 9, 5, 16, 17, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 9, 9] : Array Nat).getD i 0
  | 4 => (#[10, 9, 0, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 14, 12, 15, 12, 15, 3, 6, 4, 6, 3, 15, 12, 15, 12, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 9, 10] : Array Nat).getD i 0
  | 5 => (#[1, 0, 10, 0, 10, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 8, 9, 9, 9, 9, 9, 10, 10, 9, 9, 9, 9, 9, 8, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 0, 10, 0, 1] : Array Nat).getD i 0
  | 6 => (#[2, 1, 0, 2, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 17, 9, 9, 9, 9, 9, 1, 1, 9, 9, 9, 9, 9, 17, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 2, 0, 1, 2] : Array Nat).getD i 0
  | 7 => (#[4, 2, 0, 4, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 14, 9, 9, 9, 9, 9, 3, 3, 9, 9, 9, 9, 9, 14, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 4, 0, 2, 4] : Array Nat).getD i 0
  | 8 => (#[8, 4, 0, 8, 3, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 8, 9, 9, 9, 9, 9, 7, 7, 9, 9, 9, 9, 9, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3, 8, 0, 4, 8] : Array Nat).getD i 0
  | _ => 0

def controlDigit (t i : Nat) : Nat :=
  match t with
  | 0 => (#[5, 9, 9, 6, 9, 9, 9, 4, 4, 9, 4, 4, 9, 4, 4, 9, 4, 4, 9, 4, 4, 9, 4, 4, 9, 4, 4, 9, 4, 4, 9, 4, 4, 9, 4, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 3, 3, 0, 5, 0, 1, 3, 1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 3, 0, 0, 8, 0, 0, 3, 0, 0, 8, 0, 0, 3, 0, 0, 8, 0, 0, 3, 0, 0, 8, 0, 0, 3, 0, 0, 0, 5, 3, 1] : Array Nat).getD i 0
  | 1 => (#[6, 2, 5, 7, 9, 9, 2, 5, 4, 7, 5, 4, 2, 5, 4, 7, 5, 4, 2, 5, 4, 7, 5, 4, 2, 5, 4, 7, 5, 4, 2, 5, 4, 7, 5, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 1, 3, 1, 0, 5, 4, 6, 3, 4, 0, 1, 3, 1, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 7, 5, 4, 2, 5, 4, 7, 5, 4, 2, 5, 4, 7, 5, 4, 2, 5, 4, 7, 5, 4, 2, 5, 4, 7, 5, 4, 2, 0, 0, 7, 4, 3, 7] : Array Nat).getD i 0
  | 2 => (#[3, 6, 9, 4, 0, 0, 5, 9, 9, 4, 0, 0, 5, 9, 9, 4, 0, 0, 5, 9, 9, 4, 0, 0, 5, 9, 9, 4, 0, 0, 5, 9, 9, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 6, 2, 0, 9, 7, 2, 8, 9, 0, 2, 6, 2, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 0, 0, 5, 9, 9, 4, 0, 0, 5, 9, 9, 4, 0, 0, 5, 9, 9, 4, 0, 0, 5, 9, 9, 4, 0, 0, 5, 9, 9, 4, 0, 6, 3, 1] : Array Nat).getD i 0
  | 3 => (#[4, 9, 5, 5, 4, 9, 4, 5, 0, 5, 4, 9, 4, 5, 0, 5, 4, 9, 4, 5, 0, 5, 4, 9, 4, 5, 0, 5, 4, 9, 4, 5, 0, 5, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 2, 9, 8, 2, 9, 6, 1, 1, 7, 0, 3, 8, 8, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 4, 9, 4, 5, 0, 5, 4, 9, 4, 5, 0, 5, 4, 9, 4, 5, 0, 5, 4, 9, 4, 5, 0, 5, 4, 9, 4, 5, 0, 5, 4, 5, 0, 5] : Array Nat).getD i 0
  | 4 => (#[9, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 7, 7, 6, 9, 3, 3, 2, 3, 0, 6, 6, 8, 5, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 0, 0, 1] : Array Nat).getD i 0
  | 5 => (#[0, 0, 1, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 3, 6, 3, 6, 4, 6, 4, 6, 3, 5, 3, 6, 3, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 9, 0, 1] : Array Nat).getD i 0
  | 6 => (#[1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 8, 9, 9, 9, 9, 9, 0, 1, 0, 0, 0, 0, 0, 9, 4, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 0, 1, 0, 1, 1] : Array Nat).getD i 0
  | 7 => (#[2, 1, 0, 2, 0, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 7, 0, 0, 0, 0, 0, 2, 1, 9, 9, 9, 9, 9, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 1, 2] : Array Nat).getD i 0
  | 8 => (#[4, 2, 0, 4, 1, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 4, 0, 0, 0, 0, 0, 4, 3, 9, 9, 9, 9, 9, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 2, 4] : Array Nat).getD i 0
  | _ => 0

def controlWidth : Nat → Nat
  | 0 => 107
  | 1 => 107
  | 2 => 108
  | 3 => 108
  | 4 => 109
  | 5 => 110
  | 6 => 110
  | 7 => 110
  | 8 => 110
  | _ => 0

def controlClock : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => 1
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 0
  | _ => 0

def controlNumber : Nat → Nat
  | 0 => 13500030080030080030080030080030080000000000005131050339999999999999999449449449449449449449449449449996995
  | 1 => 73470024574524574524574524574524574500000000005131043645013149999999999457452457452457452457452457452997526
  | 2 => 136049950049950049950049950049950049999999999999262098279026300000000000004995004995004995004995004995004963
  | 3 => 505450549450549450549450549450549450000000000002883071169289299999999999945054945054945054945054945054945594
  | 4 => 1000999999999999999999999999999999999999999999995866032339677500000000000000000000000000000000000000000000099
  | 5 => 10901000000000000000000000000000000000000000000053635364646363499999999999999999999999999999999999999999990100
  | 6 => 11010999999999999999999999999999999999999999999490000010999998500000000000000000000000000000000000000000001001
  | 7 => 21021000000000000000000000000000000000000000000079999912000007999999999999999999999999999999999999999999902012
  | 8 => 42042000000000000000000000000000000000000000000049999934000004999999999999999999999999999999999999999999914024
  | _ => 0

private theorem checked_digit_cells :
    ∀ t : Fin 9,
      (List.range (controlWidth t.val)).all (fun i => decide
        (controlDigit t.val i ≤ 9 ∧
          columnSum (controlDigit t.val) (controlWidth t.val) i =
            controlRow t.val i)) = true := by
  decide

private theorem checked_canonical_scalars :
    ∀ t : Fin 9,
      0 < controlWidth t.val ∧
      0 < controlDigit t.val (controlWidth t.val-1) ∧
      value (controlDigit t.val) (controlWidth t.val) = controlNumber t.val := by
  decide

private theorem checked_numeric_properties :
    ∀ t : Fin 9,
      controlNumber t.val % 11 = 0 ∧ ¬ 3 ∣ controlNumber t.val ∧
      value (controlRow t.val) (controlWidth t.val) % 11 = 0 ∧
      ¬ 3 ∣ value (controlRow t.val) (controlWidth t.val) := by
  decide

private theorem checked_edges :
    ∀ t : Fin 8,
      carry (controlRow t.val) (controlWidth t.val) = controlClock t.val ∧
      nextWidth (controlRow t.val) (controlWidth t.val) = controlWidth (t.val+1) ∧
      (List.range (controlWidth (t.val+1))).all (fun i => decide
        (nextColumns (controlRow t.val) (controlWidth t.val) i =
          controlRow (t.val+1) i)) = true := by
  decide

private theorem checked_values :
    ∀ t : Fin 8,
      value (controlRow t.val) (controlWidth t.val) = controlNumber (t.val+1) := by
  decide

private theorem checked_profiles :
    (controlRow 0 0 = 6 ∧ controlRow 0 1 = 12 ∧
      controlRow 0 2 = 14 ∧ controlRow 0 3 = 6) ∧
    (carry (controlRow 0) 1 = 0 ∧ carry (controlRow 0) 2 = 1 ∧
      carry (controlRow 0) 3 = 1 ∧ carry (controlRow 0) 4 = 0 ∧
      carry (controlRow 0) 106 = 1 ∧ carry (controlRow 0) 105 = 1 ∧
      carry (controlRow 0) 104 = 0 ∧ carry (controlRow 0) 103 = 1) ∧
    (controlRow 1 0 = 13 ∧ controlRow 1 1 = 5 ∧
      controlRow 1 2 = 9 ∧ controlRow 1 3 = 14) ∧
    (carry (controlRow 1) 1 = 1 ∧ carry (controlRow 1) 2 = 0 ∧
      carry (controlRow 1) 3 = 0 ∧ carry (controlRow 1) 4 = 1 ∧
      carry (controlRow 1) 106 = 0 ∧ carry (controlRow 1) 105 = 1 ∧
      carry (controlRow 1) 104 = 1 ∧ carry (controlRow 1) 103 = 0) ∧
    (controlRow 2 0 = 4 ∧ controlRow 2 1 = 9 ∧
      controlRow 2 2 = 15 ∧ controlRow 2 3 = 4) ∧
    (carry (controlRow 2) 1 = 0 ∧ carry (controlRow 2) 2 = 0 ∧
      carry (controlRow 2) 3 = 1 ∧ carry (controlRow 2) 4 = 0 ∧
      carry (controlRow 2) 107 = 1 ∧ carry (controlRow 2) 106 = 1 ∧
      carry (controlRow 2) 105 = 0 ∧ carry (controlRow 2) 104 = 0) := by
  decide

private theorem checked_target_scalars :
    (controlRow 3 0 = 9 ∧ controlRow 3 1 = 9 ∧ controlRow 3 2 = 10) ∧
    controlRow 3 47 = 4 ∧
    (controlRow 3 48 = 17 ∧ controlRow 3 49 = 16 ∧
      controlRow 3 50 = 5 ∧ controlRow 3 51 = 9 ∧
      controlRow 3 52 = 13 ∧ controlRow 3 53 = 2) ∧
    controlRow 5 48 = 8 ∧ controlRow 5 49 = 9 ∧ controlRow 5 54 = 10 := by
  decide

private theorem checked_target_collar :
    (List.range 47).all (fun i => decide (3 ≤ i → controlRow 3 i = 9)) = true := by
  decide

private theorem checked_f8_collar :
    (List.range 54).all (fun i => decide (49 ≤ i → controlRow 5 i = 9)) = true := by
  decide

private theorem checked_final_small :
    (List.range 110).all (fun i => decide (controlRow 8 i ≤ 9)) = true := by
  decide

private theorem digit_cells (t : Nat) (ht : t < 9) (i : Nat)
    (hi : i < controlWidth t) :
    controlDigit t i ≤ 9 ∧
      columnSum (controlDigit t) (controlWidth t) i = controlRow t i := by
  exact of_decide_eq_true
    ((List.all_eq_true.mp (checked_digit_cells ⟨t, ht⟩))
      i (List.mem_range.mpr hi))

private theorem canonical_rows (t : Nat) (ht : t < 9) :
    Canonical (controlNumber t) (controlDigit t) (controlWidth t) := by
  have h := checked_canonical_scalars ⟨t, ht⟩
  exact ⟨h.1, fun i hi => (digit_cells t ht i hi).1, h.2.1, h.2.2⟩

private theorem represented_rows (t : Nat) (ht : t < 9) :
    ∀ i, i < controlWidth t →
      columnSum (controlDigit t) (controlWidth t) i = controlRow t i := by
  intro i hi
  exact (digit_cells t ht i hi).2

private theorem admissible_rows (t : Nat) (ht : t < 9) :
    Admissible (controlWidth t) (controlRow t) := by
  exact NormalizationBridge.admissible_congr (controlWidth t)
    (columnSum (controlDigit t) (controlWidth t)) (controlRow t)
    (NormalizationBridge.canonical_admissible
      (controlNumber t) (controlDigit t) (controlWidth t) (canonical_rows t ht))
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

private theorem physical_edges (t : Nat) (ht : t < 8) :
    carry (controlRow t) (controlWidth t) = controlClock t ∧
    nextWidth (controlRow t) (controlWidth t) = controlWidth (t+1) ∧
    ∀ i, i < controlWidth (t+1) →
      nextColumns (controlRow t) (controlWidth t) i = controlRow (t+1) i := by
  exact finite_edge _ _ _ _ _ (checked_edges ⟨t, ht⟩)

private theorem numeric_steps (t : Nat) (ht : t < 8) :
    step (controlNumber t) = controlNumber (t+1) := by
  exact (step_eq_word_value (controlNumber t) (controlDigit t)
    (controlRow t) (controlWidth t) (canonical_rows t (by omega))
    (represented_rows t (by omega))).trans (checked_values ⟨t, ht⟩)

private theorem numeric_reached :
    ∀ t, t < 9 → orbit (controlNumber 0) t = controlNumber t := by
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

/-- One explicit NG/G/NG ancestry has the complete physical F8 minimum-gap
header while all canonical numerals and all pair-row values satisfy the
late11/non3 congruences. Every finite edge uses these SAME literal rows.
This rejects a uniform11-only exclusion; it asserts no196 occurrence. -/
theorem growing_nine_fifteen_minimum_gap_divisible_eleven_control :
    let a := controlRow 0
    let b := controlRow 1
    let p := controlRow 2
    let T := nextColumns p 108
    let g := nextColumns T 108
    let e := nextColumns g 109
    let h := nextColumns e 110
    let k := nextColumns h 110
    let m := nextColumns k 110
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
  let a := controlRow 0
  let b := controlRow 1
  let p := controlRow 2
  let T := nextColumns p 108
  let g := nextColumns T 108
  let e := nextColumns g 109
  let h := nextColumns e 110
  let k := nextColumns h 110
  let m := nextColumns k 110
  have hAB := physical_edges 0 (by decide)
  have hBP := physical_edges 1 (by decide)
  have hPT := physical_edges 2 (by decide)
  have hT : ∀ i, i < 108 → T i = controlRow 3 i := hPT.2.2
  have hTG := transfer_edge T (controlRow 3) (controlRow 4) 108 109 1 hT
    (physical_edges 3 (by decide))
  have hg : ∀ i, i < 109 → g i = controlRow 4 i := hTG.2.2
  have hGE := transfer_edge g (controlRow 4) (controlRow 5) 109 110 1 hg
    (physical_edges 4 (by decide))
  have he : ∀ i, i < 110 → e i = controlRow 5 i := hGE.2.2
  have hEH := transfer_edge e (controlRow 5) (controlRow 6) 110 110 0 he
    (physical_edges 5 (by decide))
  have hh : ∀ i, i < 110 → h i = controlRow 6 i := hEH.2.2
  have hHK := transfer_edge h (controlRow 6) (controlRow 7) 110 110 0 hh
    (physical_edges 6 (by decide))
  have hk : ∀ i, i < 110 → k i = controlRow 7 i := hHK.2.2
  have hKM := transfer_edge k (controlRow 7) (controlRow 8) 110 110 0 hk
    (physical_edges 7 (by decide))
  have hm : ∀ i, i < 110 → m i = controlRow 8 i := hKM.2.2
  obtain ⟨hahead, hacuts, hbhead, hbcuts, hphead, hpcuts⟩ := checked_profiles
  obtain ⟨hsHead, hsFour, hsSuffix, hsF, hsNine, hsExit⟩ := checked_target_scalars
  have hmodsNumeric : ∀ t, t < 9 →
      controlNumber t % 11 = 0 ∧ ¬ 3 ∣ controlNumber t := by
    intro t ht
    have hs := checked_numeric_properties ⟨t, ht⟩
    exact ⟨hs.1, hs.2.1⟩
  have hmodsPair : ∀ t, t < 9 →
      value (controlRow t) (controlWidth t) % 11 = 0 ∧
      ¬ 3 ∣ value (controlRow t) (controlWidth t) := by
    intro t ht
    exact (checked_numeric_properties ⟨t, ht⟩).2.2
  have hThead : T 0 = 9 ∧ T 1 = 9 ∧ T 2 = 10 :=
    ⟨(hT 0 (by decide)).trans hsHead.1,
      (hT 1 (by decide)).trans hsHead.2.1,
      (hT 2 (by decide)).trans hsHead.2.2⟩
  have hTsuffix : T 48 = 17 ∧ T 49 = 16 ∧ T 50 = 5 ∧
      T 51 = 9 ∧ T 52 = 13 ∧ T 53 = 2 := by
    rcases hsSuffix with ⟨hs0, hs1, hs2, hs3, hs4, hs5⟩
    exact ⟨(hT 48 (by decide)).trans hs0, (hT 49 (by decide)).trans hs1,
      (hT 50 (by decide)).trans hs2, (hT 51 (by decide)).trans hs3,
      (hT 52 (by decide)).trans hs4, (hT 53 (by decide)).trans hs5⟩
  have hprefix : ∀ i, 3 ≤ i → i < 47 → T i = 9 := by
    intro i hlo hi
    have hs : 3 ≤ i → controlRow 3 i = 9 :=
      of_decide_eq_true
        ((List.all_eq_true.mp checked_target_collar) i (List.mem_range.mpr hi))
    exact (hT i (by omega)).trans (hs hlo)
  have hcollar : ∀ i, 49 ≤ i → i < 54 → e i = 9 := by
    intro i hlo hi
    have hs : 49 ≤ i → controlRow 5 i = 9 :=
      of_decide_eq_true
        ((List.all_eq_true.mp checked_f8_collar) i (List.mem_range.mpr hi))
    exact (he i (by omega)).trans (hs hlo)
  have hsmall : ∀ i, i < 110 → m i ≤ 9 := by
    intro i hi
    have hs : controlRow 8 i ≤ 9 :=
      of_decide_eq_true
        ((List.all_eq_true.mp checked_final_small) i (List.mem_range.mpr hi))
    rw [hm i hi]
    exact hs
  have hExactTail :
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
    simp only [hTG.2.1, hGE.2.1]
    exact ⟨hEH.1, hHK.1, hKM.1, hsmall,
      (he 48 (by decide)).trans hsF, (he 49 (by decide)).trans hsNine,
      hcollar, (he 54 (by decide)).trans hsExit⟩
  exact ⟨canonical_rows,
    represented_rows,
    admissible_rows,
    physical_edges,
    numeric_steps,
    fun t ht => checked_values ⟨t, ht⟩,
    numeric_reached,
    hmodsNumeric,
    hmodsPair,
    by decide,
    hAB.1,
    hBP.1,
    hPT.1,
    hAB.2.1,
    hBP.2.1,
    hPT.2.1,
    hahead,
    hacuts,
    hbhead,
    hbcuts,
    hphead,
    hpcuts,
    hThead,
    hprefix,
    (hT 47 (by decide)).trans hsFour,
    by decide,
    hTsuffix,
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
    (he 48 (by decide)).trans hsF,
    (he 49 (by decide)).trans hsNine,
    hcollar,
    (he 54 (by decide)).trans hsExit,
    hsmall,
    hT,
    hg,
    he,
    hh,
    hk,
    hm,
    hExactTail⟩

#print axioms growing_nine_fifteen_minimum_gap_divisible_eleven_control

end P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineFifteenMinimumGapElevenControl
