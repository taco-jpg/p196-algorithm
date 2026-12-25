import P196.Direct196Nongrowth.Q1127NineRunCompletion

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false

example (k : Nat) :
    ∃ (n : Nat) (d e1 e2 e3 : Nat → Nat),
      Canonical n d (2*k+9) ∧
      [columnSum d (2*k+9) 0,columnSum d (2*k+9) 1,columnSum d (2*k+9) 2]=[11,2,7] ∧
      (∀ i : Nat, 3≤i → i<k+4 → columnSum d (2*k+9) i=9) ∧
      columnSum d (2*k+9) (k+4)=10 ∧
      Canonical (orbit n 1) e1 (2*k+10) ∧
      Canonical (orbit n 2) e2 (2*k+10) ∧
      Canonical (orbit n 3) e3 (2*k+10) ∧
      carry (columnSum d (2*k+9)) (2*k+9)=1 ∧
      carry (columnSum e1 (2*k+10)) (2*k+10)=0 ∧
      carry (columnSum e2 (2*k+10)) (2*k+10)=0 ∧
      carry (columnSum e3 (2*k+10)) (2*k+10)=0 ∧
      (∀ j : Nat, j<4 → ¬ Palindrome (orbit n j)) ∧
      Palindrome (orbit n 4) :=
  P196.Direct196Nongrowth.Q1127NineRunCompletion.arbitrarily_long_nine_completion k

#print axioms P196.Direct196Nongrowth.Q1127NineRunCompletion.arbitrarily_long_nine_completion
