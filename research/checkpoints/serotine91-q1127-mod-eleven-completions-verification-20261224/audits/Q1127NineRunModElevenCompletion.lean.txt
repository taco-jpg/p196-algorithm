import P196.Direct196Nongrowth.Q1127NineRunModElevenCompletion

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false

example (B : Nat) :
    ∃ (k n : Nat) (d e1 e2 e3 : Nat → Nat),
      B < 2*k+9 ∧
      B < k+1 ∧
      k%2=1 ∧
      0<n ∧
      n%11=0 ∧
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
  P196.Direct196Nongrowth.Q1127NineRunModElevenCompletion.arbitrarily_wide_mod_eleven_completion B

#print axioms P196.Direct196Nongrowth.Q1127NineRunModElevenCompletion.arbitrarily_wide_mod_eleven_completion
