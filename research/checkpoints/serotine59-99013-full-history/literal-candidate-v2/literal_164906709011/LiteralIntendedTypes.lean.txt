import P196.Serotine59.Leaf99013.Literal

namespace P196.Serotine59.Leaf99013.LiteralIntendedTypes
open Lychrel196 DecimalDigits
open P196.Serotine59.Leaf99013

set_option autoImplicit false
set_option Elab.async false

example : Contract Literal.seed Literal.digits Literal.traceWidth :=
  Literal.literal_contract

example :
    0 < Literal.seed ∧ Literal.seed % 11 = 0 ∧ Literal.seed % 3 ≠ 0 ∧
    Palindrome (orbit Literal.seed 9) ∧
    (∀ j, j < 9 → ¬ Palindrome (orbit Literal.seed j)) := by
  exact ⟨Literal.literal_contract.positive, Literal.literal_contract.seed_mod11,
    Literal.literal_contract.seed_mod3, Literal.literal_contract.first_palindrome,
    Literal.literal_contract.earlier_nonpalindrome⟩

example : ∃ seed : Nat, ∃ digits : Nat → Nat → Nat, ∃ width : Nat → Nat,
    Contract seed digits width := Literal.literal_witness

#print axioms P196.Serotine59.Leaf99013.Literal.literal_contract
#print axioms P196.Serotine59.Leaf99013.Literal.literal_witness
end P196.Serotine59.Leaf99013.LiteralIntendedTypes
