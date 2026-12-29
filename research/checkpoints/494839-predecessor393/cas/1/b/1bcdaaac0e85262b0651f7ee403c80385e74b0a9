import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal65ThirteenEightFourteenSixSevenClosed
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row66 (a : Fin 2) : List Nat :=
  (step 65 [5,13,8,14,16,7] a.val).take 6
def row67 (a b : Fin 2) : List Nat :=
  (step 66 (row66 a) b.val).take 6
def row68 (a b c : Fin 2) : List Nat :=
  (step 67 (row67 a b) c.val).take 6
def row69 (a b c d : Fin 2) : List Nat :=
  (step 68 (row68 a b c) d.val).take 5

theorem early_profile (a b c d : Fin 2) :
    row69 a b c d=[12,10,1,1,(row69 a b c d).getD 4 0] ∧
    1≤(row69 a b c d).getD 4 0 ∧ (row69 a b c d).getD 4 0≤4 := by
  have checked : ∀ a b c d : Fin 2,
      row69 a b c d=[12,10,1,1,(row69 a b c d).getD 4 0] ∧
      1≤(row69 a b c d).getD 4 0 ∧ (row69 a b c d).getD 4 0≤4 := by
    decide +kernel
  exact checked a b c d

def row70 (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 69 [12,10,1,1,w.val] a.val).take 5
def row71 (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 70 (row70 w a) b.val).take 5
def row72 (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 71 (row71 w a b) c.val).take 5
def row73 (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 72 (row72 w a b c) d.val).take 4

theorem late_third (w : Fin 19) (a b c d : Fin 2)
    (lower : 1≤w.val) (upper : w.val≤4) :
    (row73 w a b c d).getD 2 0≤10 := by
  have checked : ∀ (w : Fin 19) (a b c d : Fin 2),
      1≤w.val → w.val≤4 → (row73 w a b c d).getD 2 0≤10 := by
    decide +kernel
  exact checked w a b c d lower upper

#print axioms early_profile
#print axioms late_third
end W20ScalarT240.Terminal65ThirteenEightFourteenSixSevenClosed
