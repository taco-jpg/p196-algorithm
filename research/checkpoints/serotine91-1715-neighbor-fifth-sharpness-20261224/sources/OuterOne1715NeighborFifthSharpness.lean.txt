import P196.Foundations.LychrelDigitSums

/-!
Exactly three canonical ordinary source-to-successor controls attaining
the incoming (1,7,15,k) upper bound C4 = k+1, for k=10,11,14.
These are not claims about occurrence in the orbit starting at 196.
Status: complete excluded proof source; native verification pending.
The private canonical helper follows the previously accepted
OuterOne17159LiteralControl Foundation-only pattern.
-/
namespace P196.Direct196Nongrowth.OuterOne1715NeighborFifthSharpness

open Lychrel196 DecimalDigits

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def digits (n i : Nat) : Nat := (n / 10 ^ i) % 10

private theorem digits_bounded (n i : Nat) : digits n i ≤ 9 := by
  have h := Nat.mod_lt (n / 10 ^ i) (by decide : 0 < 10)
  unfold digits
  omega

private theorem canonical_of_certificate (n L : Nat)
    (h : 0 < L ∧ 0 < digits n (L - 1) ∧ value (digits n) L = n) :
    Canonical n (digits n) L := by
  exact ⟨h.1, fun i _ => digits_bounded n i, h.2.1, h.2.2⟩

/-- The literal k=10 source has an actual successor whose fifth coefficient is 11. -/
theorem sharpness_fourth10 :
  0 < 10000991969 ∧
  step 10000991969 = 106920891970 ∧
  Canonical 10000991969 (digits 10000991969) 11 ∧
  Canonical (step 10000991969) (digits (step 10000991969)) 12 ∧
  (List.range 11).map
      (fun i => columnSum (digits 10000991969) 11 i) =
    [10,6,9,1,9,18,9,1,9,6,10] ∧
  carry (columnSum (digits 10000991969) 11) 11 = 1 ∧
  (List.range 12).map
      (fun i => columnSum (digits (step 10000991969)) 12 i) =
    [1,7,15,10,11,8,8,11,10,15,7,1] ∧
  columnSum (digits (step 10000991969)) 12 4 = 11 := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · apply canonical_of_certificate
    decide
  · apply canonical_of_certificate
    decide

/-- The literal k=11 source has an actual successor whose fifth coefficient is 12. -/
theorem sharpness_fourth11 :
  0 < 10000992969 ∧
  step 10000992969 = 106930892970 ∧
  Canonical 10000992969 (digits 10000992969) 11 ∧
  Canonical (step 10000992969) (digits (step 10000992969)) 12 ∧
  (List.range 11).map
      (fun i => columnSum (digits 10000992969) 11 i) =
    [10,6,9,2,9,18,9,2,9,6,10] ∧
  carry (columnSum (digits 10000992969) 11) 11 = 1 ∧
  (List.range 12).map
      (fun i => columnSum (digits (step 10000992969)) 12 i) =
    [1,7,15,11,12,8,8,12,11,15,7,1] ∧
  columnSum (digits (step 10000992969)) 12 4 = 12 := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · apply canonical_of_certificate
    decide
  · apply canonical_of_certificate
    decide

/-- The literal k=14 source has an actual successor whose fifth coefficient is 15. -/
theorem sharpness_fourth14 :
  0 < 10000995969 ∧
  step 10000995969 = 106960895970 ∧
  Canonical 10000995969 (digits 10000995969) 11 ∧
  Canonical (step 10000995969) (digits (step 10000995969)) 12 ∧
  (List.range 11).map
      (fun i => columnSum (digits 10000995969) 11 i) =
    [10,6,9,5,9,18,9,5,9,6,10] ∧
  carry (columnSum (digits 10000995969) 11) 11 = 1 ∧
  (List.range 12).map
      (fun i => columnSum (digits (step 10000995969)) 12 i) =
    [1,7,15,14,15,8,8,15,14,15,7,1] ∧
  columnSum (digits (step 10000995969)) 12 4 = 15 := by
  refine ⟨by decide, by decide, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · apply canonical_of_certificate
    decide
  · apply canonical_of_certificate
    decide

#print axioms sharpness_fourth10
#print axioms sharpness_fourth11
#print axioms sharpness_fourth14

end P196.Direct196Nongrowth.OuterOne1715NeighborFifthSharpness
