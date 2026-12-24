import P196.Direct196Overflow.AZeroPositiveResidueControl

/-! One genuine incoming nongrowth edge for a different representative
of the SAME paired H word. This is an ordinary positive control, not an
orbit196 witness and not a counterexample to P196. -/
namespace Direct196Overflow.AZeroIncomingResidueControl
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

def seed : Nat := 4255555795689854874444424
def alternateH : Nat := 8500000580279720849999948
def rowNumber (t : Nat) : Nat :=
  if t = 0 then seed else if t = 1 then alternateH else
    AZeroPositiveResidueControl.rowNumber (t - 1)

/-- The new incoming edge joins the exact previous control at G. -/
theorem incoming_trace :
    0 < seed ∧ ∀ t : Fin 7, orbit seed t.val = rowNumber t.val := by
  decide +kernel

/-- Its H has the complete same paired profile, despite different digits. -/
theorem same_paired_profile :
    wordPrefix (columnSum (fun i => alternateH / 10 ^ i % 10) 25) 25 =
      wordPrefix (AZeroPositiveResidueControl.rowColumns 0) 25 ∧
    wordPrefix (columnSum (fun i => seed / 10 ^ i % 10) 25) 6 =
      [8,4,9,9,9,9] ∧
    seed < 10 ^ 25 ∧ 10 ^ 24 ≤ seed ∧
    alternateH < 10 ^ 25 ∧ 10 ^ 24 ≤ alternateH := by
  decide +kernel

/-- The first palindrome is at6; all seven rows retain the residue restriction. -/
theorem first_palindrome_and_residues :
    (∀ t, t < 6 → ¬ Palindrome (orbit seed t)) ∧
    Palindrome (orbit seed 6) ∧
    ∀ t : Fin 7, orbit seed t.val % 3 ≠ 0 ∧
      orbit seed t.val % 9 ≠ 0 ∧ orbit seed t.val % 11 = 0 := by
  refine ⟨noPalindromeFor_sound 6 seed (by decide +kernel), ?_, ?_⟩
  · decide +kernel
  · decide +kernel

#print axioms incoming_trace
#print axioms same_paired_profile
#print axioms first_palindrome_and_residues
end Direct196Overflow.AZeroIncomingResidueControl
