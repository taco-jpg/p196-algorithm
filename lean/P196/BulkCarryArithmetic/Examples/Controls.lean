import P196.BulkCarryArithmetic.Examples.Accounting

/-! Literal finite counterexamples, keeping finite controls separate from
the all-time bulk theorems and from ordinary infinite-orbit existence. -/

namespace PaperBulkExamples

open PaperBulkFixedPoints PaperMixedCarries Lychrel196 DecimalQuantitativeMass

theorem periodic_bulk_immediate_palindrome :
    ¬ Palindrome 21110 ∧ Agent109.pairWord 21110=List.replicate 5 2 ∧
    step 21110=22222 ∧ Palindrome 22222 := by
  decide +kernel

def seed3 : Nat := 15992972972972970000000000001100
def seed4A : Nat := 89939983998399839980610061006100610120

theorem embedding3_source :
    Agent109.pairWord seed3=template [1,5,10,10] [2,9,7] [] 4 := by
  decide +kernel

theorem embedding4A_source :
    Agent109.pairWord seed4A=template [8,11,10] [3,10,15,8] [] 4 := by
  decide +kernel

theorem embedding3_failed_return :
    Agent109.pairWord (orbit seed3 24)≠template [1,5,10,10] [2,9,7] [] 5 ∧
    decimalLength (orbit seed3 24)=38 ∧
    (template [1,5,10,10] [2,9,7] [] 5).length=38 := by
  simp only [← PaperThreeRun.digits_length]
  decide +kernel

theorem embedding4A_failed_return :
    Agent109.pairWord (orbit seed4A 16)≠template [8,11,10] [3,10,15,8] [] 5 ∧
    decimalLength (orbit seed4A 16)=45 ∧
    (template [8,11,10] [3,10,15,8] [] 5).length=46 := by
  simp only [← PaperThreeRun.digits_length]
  decide +kernel

def numericClock (n t : Nat) : Bool :=
  decide (decimalLength (orbit n t)<decimalLength (orbit n (t+1)))

theorem embedding3_clock_control :
    (∀ t : Fin 31, numericClock seed3 t.val=cycle3.clock t.val) ∧
    numericClock seed3 31≠cycle3.clock 31 := by
  simp only [numericClock,← PaperThreeRun.digits_length]
  decide +kernel

theorem embedding4A_clock_control :
    (∀ t : Fin 13, numericClock seed4A t.val=cycle4A.clock t.val) ∧
    numericClock seed4A 13≠cycle4A.clock 13 := by
  simp only [numericClock,← PaperThreeRun.digits_length]
  decide +kernel

/-- REPORT_214's three-overflow sharpness witness and first palindrome. -/
theorem three_overflows_sharp :
    (List.range 5).map (orbit 9129)=[9129,18348,102729,1029930,1429131] ∧
    (List.range 5).map (fun t => decimalLength (orbit 9129 t))=[4,5,6,7,7] ∧
    (∀ t : Fin 11, ¬ Palindrome (orbit 9129 t.val)) ∧ Palindrome (orbit 9129 11) := by
  simp only [← PaperThreeRun.digits_length]
  decide +kernel

/-- The coefficient nine invalidates the unqualified alternating-zero law.
All cyclic directional carries and the overflow alignment are present. -/
theorem neutral_alternating_counterexample :
    CyclicStep 4 true (row 4 [10,9,0,0]) (row 4 [1,0,10,0])
      (row 4 [0,1,1,0]) (row 4 [1,0,0,0]) := by
  apply checked_step 4 (by decide)
  unfold LocalCheck
  decide +kernel

theorem counterexample_alternating_charge :
    ((row 4 [1,0,10,0] 0 : Int) - row 4 [1,0,10,0] 1 +
      row 4 [1,0,10,0] 2 - row 4 [1,0,10,0] 3)=11 := by decide +kernel

/-- Both exact steps in the saturated-alphabet counterexample. -/
theorem saturated_alphabet_not_closed :
    CyclicStep 3 true (row 3 [2,4,6]) (row 3 [8,6,10])
      (row 3 [0,0,0]) (row 3 [0,0,0]) ∧
    CyclicStep 3 true (row 3 [8,6,10]) (row 3 [9,14,7])
      (row 3 [1,0,0]) (row 3 [0,0,1]) := by
  constructor <;> apply checked_step 3 (by decide) <;> unfold LocalCheck <;> decide +kernel

#print axioms periodic_bulk_immediate_palindrome
#print axioms embedding3_source
#print axioms embedding4A_source
#print axioms embedding3_failed_return
#print axioms embedding4A_failed_return
#print axioms embedding3_clock_control
#print axioms embedding4A_clock_control
#print axioms three_overflows_sharp
#print axioms neutral_alternating_counterexample
#print axioms saturated_alphabet_not_closed

end PaperBulkExamples
