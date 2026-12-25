import P196.Direct196Nongrowth.Q11279999ExplicitCompletion

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false

example :
    Canonical 614555554444315 (fun i : Nat => ([5,1,3,4,4,4,4,5,5,5,5,5,4,1,6] : List Nat)[i]!) 15 ∧
    [columnSum (fun i : Nat => ([5,1,3,4,4,4,4,5,5,5,5,5,4,1,6] : List Nat)[i]!) 15 0,columnSum (fun i : Nat => ([5,1,3,4,4,4,4,5,5,5,5,5,4,1,6] : List Nat)[i]!) 15 1,columnSum (fun i : Nat => ([5,1,3,4,4,4,4,5,5,5,5,5,4,1,6] : List Nat)[i]!) 15 2,columnSum (fun i : Nat => ([5,1,3,4,4,4,4,5,5,5,5,5,4,1,6] : List Nat)[i]!) 15 3,columnSum (fun i : Nat => ([5,1,3,4,4,4,4,5,5,5,5,5,4,1,6] : List Nat)[i]!) 15 4,columnSum (fun i : Nat => ([5,1,3,4,4,4,4,5,5,5,5,5,4,1,6] : List Nat)[i]!) 15 5,columnSum (fun i : Nat => ([5,1,3,4,4,4,4,5,5,5,5,5,4,1,6] : List Nat)[i]!) 15 6] = [11,2,7,9,9,9,9] ∧
    614555554444315 % 11 = 0 ∧
    (∀ i : Nat, i < 4 → ¬ Palindrome (orbit 614555554444315 i)) ∧
    (carry (columnSum (fun i : Nat => ([5,1,3,4,4,4,4,5,5,5,5,5,4,1,6] : List Nat)[i]!) 15) 15 = 1 ∧
     carry (nextColumns (columnSum (fun i : Nat => ([5,1,3,4,4,4,4,5,5,5,5,5,4,1,6] : List Nat)[i]!) 15) 15) 16 = 0 ∧
     carry (nextColumns (nextColumns (columnSum (fun i : Nat => ([5,1,3,4,4,4,4,5,5,5,5,5,4,1,6] : List Nat)[i]!) 15) 15) 16) 16 = 0 ∧
     carry (nextColumns (nextColumns (nextColumns (columnSum (fun i : Nat => ([5,1,3,4,4,4,4,5,5,5,5,5,4,1,6] : List Nat)[i]!) 15) 15) 16) 16) 16 = 0) ∧
    orbit 614555554444315 4 = 9998999339998999 ∧
    Palindrome (orbit 614555554444315 4) :=
  P196.Direct196Nongrowth.Q11279999ExplicitCompletion.explicit_completion

#print axioms P196.Direct196Nongrowth.Q11279999ExplicitCompletion.explicit_completion
