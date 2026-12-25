import P196.Direct196Nongrowth.FutureSixLowSeventh

/-! A closed arbitrary-start incoming000 / outgoing1000 witness.
The producer enumerates only one complete width15 Q word to depth3.
This module proves the selected numeric witness; it does not certify
completeness of that enumeration or occurrence on the orbit of196. -/
namespace P196.Direct196Nongrowth.Q11279999Incoming000Completion
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def row0Digits (j : Nat) : Nat := ([0,0,6,1,0,0,0,3,3,8,9,9,9,7,1] : List Nat)[j]!
def row1Digits (j : Nat) : Nat := ([1,7,5,1,0,9,3,6,3,8,9,0,6,8,1] : List Nat)[j]!
def row2Digits (j : Nat) : Nat := ([2,5,2,2,9,7,7,2,7,7,0,2,1,6,3] : List Nat)[j]!
def row3Digits (j : Nat) : Nat := ([5,1,4,4,9,4,5,5,4,5,0,5,3,1,6] : List Nat)[j]!
def row4Digits (j : Nat) : Nat := ([1,3,7,9,9,9,9,0,0,0,0,0,8,2,1,1] : List Nat)[j]!
def row5Digits (j : Nat) : Nat := ([2,4,9,7,0,0,0,1,0,9,9,9,7,0,5,2] : List Nat)[j]!
def row6Digits (j : Nat) : Nat := ([4,9,9,4,0,0,0,2,1,9,9,9,4,0,0,5] : List Nat)[j]!
def row7Digits (j : Nat) : Nat := ([9,9,9,8,9,9,9,3,3,9,9,9,8,9,9,9] : List Nat)[j]!

private theorem canonical_row0 :
    Canonical (orbit 179998330001600 0) row0Digits 15 := by
  refine ⟨by decide,?_,by decide,by decide⟩
  intro j hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem canonical_row1 :
    Canonical (orbit 179998330001600 1) row1Digits 15 := by
  refine ⟨by decide,?_,by decide,by decide⟩
  intro j hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem canonical_row2 :
    Canonical (orbit 179998330001600 2) row2Digits 15 := by
  refine ⟨by decide,?_,by decide,by decide⟩
  intro j hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem canonical_row3 :
    Canonical (orbit 179998330001600 3) row3Digits 15 := by
  refine ⟨by decide,?_,by decide,by decide⟩
  intro j hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem canonical_row4 :
    Canonical (orbit 179998330001600 4) row4Digits 16 := by
  refine ⟨by decide,?_,by decide,by decide⟩
  intro j hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem canonical_row5 :
    Canonical (orbit 179998330001600 5) row5Digits 16 := by
  refine ⟨by decide,?_,by decide,by decide⟩
  intro j hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem canonical_row6 :
    Canonical (orbit 179998330001600 6) row6Digits 16 := by
  refine ⟨by decide,?_,by decide,by decide⟩
  intro j hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem canonical_row7 :
    Canonical (orbit 179998330001600 7) row7Digits 16 := by
  refine ⟨by decide,?_,by decide,by decide⟩
  intro j hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem no_earlier_palindrome :
    ∀ i : Nat, i < 7 → ¬ Palindrome (orbit 179998330001600 i) := by
  intro i hi
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem orbit_seven : orbit 179998330001600 7 = 9998999339998999 := by decide

theorem explicit_incoming_completion :
    Canonical (orbit 179998330001600 0) row0Digits 15 ∧
    Canonical (orbit 179998330001600 1) row1Digits 15 ∧
    Canonical (orbit 179998330001600 2) row2Digits 15 ∧
    Canonical (orbit 179998330001600 3) row3Digits 15 ∧
    Canonical (orbit 179998330001600 4) row4Digits 16 ∧
    Canonical (orbit 179998330001600 5) row5Digits 16 ∧
    Canonical (orbit 179998330001600 6) row6Digits 16 ∧
    Canonical (orbit 179998330001600 7) row7Digits 16 ∧
    [columnSum row0Digits 15 0,columnSum row0Digits 15 1,columnSum row0Digits 15 2,columnSum row0Digits 15 3,columnSum row0Digits 15 4,columnSum row0Digits 15 5,columnSum row0Digits 15 6,columnSum row0Digits 15 7,columnSum row0Digits 15 8,columnSum row0Digits 15 9,columnSum row0Digits 15 10,columnSum row0Digits 15 11,columnSum row0Digits 15 12,columnSum row0Digits 15 13,columnSum row0Digits 15 14] = [1,7,15,10,9,8,3,6,3,8,9,10,15,7,1] ∧
    [columnSum row1Digits 15 0,columnSum row1Digits 15 1,columnSum row1Digits 15 2,columnSum row1Digits 15 3,columnSum row1Digits 15 4,columnSum row1Digits 15 5,columnSum row1Digits 15 6,columnSum row1Digits 15 7,columnSum row1Digits 15 8,columnSum row1Digits 15 9,columnSum row1Digits 15 10,columnSum row1Digits 15 11,columnSum row1Digits 15 12,columnSum row1Digits 15 13,columnSum row1Digits 15 14] = [2,15,11,1,9,17,6,12,6,17,9,1,11,15,2] ∧
    [columnSum row2Digits 15 0,columnSum row2Digits 15 1,columnSum row2Digits 15 2,columnSum row2Digits 15 3,columnSum row2Digits 15 4,columnSum row2Digits 15 5,columnSum row2Digits 15 6,columnSum row2Digits 15 7,columnSum row2Digits 15 8,columnSum row2Digits 15 9,columnSum row2Digits 15 10,columnSum row2Digits 15 11,columnSum row2Digits 15 12,columnSum row2Digits 15 13,columnSum row2Digits 15 14] = [5,11,3,4,9,14,14,4,14,14,9,4,3,11,5] ∧
    [columnSum row3Digits 15 0,columnSum row3Digits 15 1,columnSum row3Digits 15 2,columnSum row3Digits 15 3,columnSum row3Digits 15 4,columnSum row3Digits 15 5,columnSum row3Digits 15 6,columnSum row3Digits 15 7,columnSum row3Digits 15 8,columnSum row3Digits 15 9,columnSum row3Digits 15 10,columnSum row3Digits 15 11,columnSum row3Digits 15 12,columnSum row3Digits 15 13,columnSum row3Digits 15 14] = [11,2,7,9,9,9,9,10,9,9,9,9,7,2,11] ∧
    179998330001600 % 11 = 0 ∧
    (∀ i : Nat, i < 7 → ¬ Palindrome (orbit 179998330001600 i)) ∧
    [carry (columnSum row0Digits 15) 15,carry (columnSum row1Digits 15) 15,carry (columnSum row2Digits 15) 15,carry (columnSum row3Digits 15) 15,carry (columnSum row4Digits 16) 16,carry (columnSum row5Digits 16) 16,carry (columnSum row6Digits 16) 16] = [0,0,0,1,0,0,0] ∧
    [orbit 179998330001600 0,orbit 179998330001600 1,orbit 179998330001600 2,orbit 179998330001600 3,orbit 179998330001600 4,orbit 179998330001600 5,orbit 179998330001600 6,orbit 179998330001600 7] = [179998330001600,186098363901571,361207727792252,613505455494415,1128000009999731,2507999010007942,5004999120004994,9998999339998999] ∧
    orbit 179998330001600 7 = 9998999339998999 ∧
    Palindrome (orbit 179998330001600 7) := by
  refine ⟨canonical_row0,canonical_row1,canonical_row2,canonical_row3,canonical_row4,canonical_row5,canonical_row6,canonical_row7,by decide,by decide,by decide,by decide,by decide,no_earlier_palindrome,by decide,by decide,orbit_seven,?_⟩
  rw [orbit_seven]
  decide

#print axioms explicit_incoming_completion
end P196.Direct196Nongrowth.Q11279999Incoming000Completion
