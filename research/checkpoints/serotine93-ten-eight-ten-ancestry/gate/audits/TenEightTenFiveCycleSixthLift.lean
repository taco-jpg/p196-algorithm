import P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleSixthLift

/-!
UNCOMPILED imported expected-type audit.
Both occurrences of the restricted predecessor relation are fully expanded:
the original enumerator is filtered by the nine literal phase transitions.
The tree is the fixed data constant; no accepted certificate is assumed.
No other six-prefix route or actual196 orbit is excluded by this statement.
-/
open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

#check (P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleSixthLift.sixth_column_cycle_certificate :
  CheckedRows P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleSixthLift.rankTree
    (fun p : List Nat =>
      (prefixPredecessors p).filter (fun q => decide (
        (p.take 5 = [1,4,5,9,15] ∧ q.take 5 = [10,3,2,7,8]) ∨
        (p.take 5 = [10,3,2,7,8] ∧ q.take 5 = [5,1,11,3,4]) ∨
        (p.take 5 = [5,1,11,3,4] ∧ q.take 5 = [2,10,15,1,2]) ∨
        (p.take 5 = [2,10,15,1,2] ∧ q.take 5 = [1,5,7,10,10]) ∨
        (p.take 5 = [1,5,7,10,10] ∧ q.take 5 = [10,4,12,7,3]) ∨
        (p.take 5 = [10,4,12,7,3] ∧ q.take 5 = [9,14,7,0,3]) ∨
        (p.take 5 = [9,14,7,0,3] ∧ q.take 5 = [4,17,3,0,1]) ∨
        (p.take 5 = [4,17,3,0,1] ∧ q.take 5 = [2,8,11,9,10]) ∨
        (p.take 5 = [2,8,11,9,10] ∧ q.take 5 = [1,4,5,9,15])))) ∧
  (∀ x : Fin 19,
    checkInitial P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleSixthLift.rankTree
      9 ([1,4,5,9,15] ++ [x.val]) = true) ∧
  (∀ (x : Fin 19) (z : List Nat),
    ¬ BackPath (fun p q : List Nat =>
        q ∈ (prefixPredecessors p).filter (fun r => decide (
          (p.take 5 = [1,4,5,9,15] ∧ r.take 5 = [10,3,2,7,8]) ∨
          (p.take 5 = [10,3,2,7,8] ∧ r.take 5 = [5,1,11,3,4]) ∨
          (p.take 5 = [5,1,11,3,4] ∧ r.take 5 = [2,10,15,1,2]) ∨
          (p.take 5 = [2,10,15,1,2] ∧ r.take 5 = [1,5,7,10,10]) ∨
          (p.take 5 = [1,5,7,10,10] ∧ r.take 5 = [10,4,12,7,3]) ∨
          (p.take 5 = [10,4,12,7,3] ∧ r.take 5 = [9,14,7,0,3]) ∨
          (p.take 5 = [9,14,7,0,3] ∧ r.take 5 = [4,17,3,0,1]) ∨
          (p.take 5 = [4,17,3,0,1] ∧ r.take 5 = [2,8,11,9,10]) ∨
          (p.take 5 = [2,8,11,9,10] ∧ r.take 5 = [1,4,5,9,15]))))
      10 ([1,4,5,9,15] ++ [x.val]) z))
#print axioms P196.Actual196NongrowthAdjacency.TenEightTenFiveCycleSixthLift.sixth_column_cycle_certificate
