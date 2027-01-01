import P3AlternatingAmplitudeSplit
namespace Fusion196.P3SplitCarryCongruence
open Agent107.FoldedTransducer Fusion196.NeutralSwitchCompleteFamily
open Fusion196.MultiwallRecharge (decode check_sound)
open Fusion196.P3AlternatingAmplitudeSplit (seg row center)
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- Draft: no compiler in the authoring runtime. Original G continuation.
def outSeg (i : Nat) : List Nat :=
  ([[2,3,2,1,1,7,8,9,16,8,10,9,8,10],
    [9,8,10],
    [9,8,10,9,8,10,9,8,10,9,8,10,9,8,10,8,17,18,18,18,17,8,10,8],
    [9,10,8,9,10,8],
    [9,10,8,9,10,8,9,10,8,10,1,0,0,0,1,10,8,10],
    [9,8,10],
    [9,8,10,9,8,10,9,8,10,9,8,10,9,8,10,9,8,10,7,8,0,14,12]]
    : List (List Nat)).getD i []
def row12 (u w v : Nat) : Word :=
  ⟨outSeg 0 ++ copies (outSeg 1) u ++ outSeg 2 ++
   copies (outSeg 3) w ++ outSeg 4 ++ copies (outSeg 5) v ++
   outSeg 6 ++ [13], none⟩
def portU : State := ⟨1,0,1,1,true⟩
def portV : State := ⟨1,1,0,8,true⟩
def portEnd : State := ⟨1,1,1,8,true⟩
theorem w0 : Walk (initial 1) portU (seg 11 0) (outSeg 0) :=
  check_sound _ _ _ _ (([32,31,20,0,12,36,21,18,28,29,11,28,29,11]:List Nat).map (decode 1)) (by decide +kernel)
theorem w1 : Walk portU portU (seg 11 1) (outSeg 1) :=
  check_sound _ _ _ _ (([28,29,11]:List Nat).map (decode 1)) (by decide +kernel)
theorem w2 : Walk portU portV (seg 11 2) (outSeg 2) :=
  check_sound _ _ _ _ (([28,29,11,28,29,11,28,29,11,28,29,11,28,29,11,38,39,39,39,39,27,11,10,28]:List Nat).map (decode 1)) (by decide +kernel)
theorem w3 : Walk portV portV (seg 11 3) (outSeg 3) :=
  check_sound _ _ _ _ (([11,10,28,11,10,28]:List Nat).map (decode 1)) (by decide +kernel)
theorem w4 : Walk portV portU (seg 11 4) (outSeg 4) :=
  check_sound _ _ _ _ (([11,10,28,11,10,28,11,10,28,1,0,0,0,0,12,28,29,11]:List Nat).map (decode 1)) (by decide +kernel)
theorem w5 : Walk portU portU (seg 11 5) (outSeg 5) :=
  check_sound _ _ _ _ (([28,29,11]:List Nat).map (decode 1)) (by decide +kernel)
theorem w6 : Walk portU portEnd (seg 11 6) (outSeg 6) :=
  check_sound _ _ _ _ (([28,29,11,28,29,11,28,29,11,28,29,11,28,29,11,28,29,11,37,20,29,15,38]:List Nat).map (decode 1)) (by decide +kernel)
theorem step11 (u w v : Nat) : CompleteStep (row 11 u w v) (row12 u w v) := by
  have h := appendWalk (appendWalk (appendWalk (appendWalk (appendWalk
    (appendWalk w0 (repeatWalk w1 u)) w2) (repeatWalk w3 w)) w4)
    (repeatWalk w5 v)) w6
  refine ⟨1,portEnd,outSeg 0 ++ copies (outSeg 1) u ++ outSeg 2 ++
    copies (outSeg 3) w ++ outSeg 4 ++ copies (outSeg 5) v ++ outSeg 6,
    by decide,?_,?_,?_,?_⟩
  · simpa only [row,List.append_assoc] using h
  · change Terminal portEnd (center 11)
    decide +kernel
  · have ht : (terminalExtra portEnd (center 11)).toList = [13] := by decide +kernel
    simp only [row12,ht,List.append_assoc]
  · change terminalCenter portEnd (center 11) = none
    decide +kernel

-- Exact local complement law for genuine carries, without a chosen clock.
theorem complement_column (q a b : Nat)
    (hq : q ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hab : a+b=1) :
    (q+a)/10 + (18-q+b)/10 = 1 ∧
    (q+a)%10 + (18-q+b)%10 = 9 := by omega

-- With the physically derived affine masses and carry counts, the first
-- eleven clocks cannot all be certified by the generalized first moment.
theorem split_moment_gap (k : Nat) :
    (79+3*k)%9 = (709+27*k)%9 ∨
    (78+3*k)%9 = 0 ∨
    (75+3*k)%9 = 0 := by omega

-- Clock 11 is different: every parameter class passes the growth-adjusted test.
theorem split_clock11_nonzero (k : Nat) :
    (84+3*k)%9 ≠ (722+27*k)%9 := by omega

-- Exact arithmetic mass balance for clock 11.
theorem split_clock11_balance (k : Nat) :
    2*(722+27*k) = (688+27*k)+9*(84+3*k) := by omega

#print axioms step11
#print axioms complement_column
#print axioms split_moment_gap
#print axioms split_clock11_nonzero
#print axioms split_clock11_balance
end Fusion196.P3SplitCarryCongruence
