import P196.OriginalMotifScalarBoundaryReturnBudget
open P196.OriginalMotifScalarBoundaryLift P196.OriginalMotifScalarBoundaryReturnBudget
#check (scalar_legal_return_width_budget : ∀ (S p : Nat) (x y d g : Nat → Nat),
    0<S →
    (∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t)) →
    x p=x 0 → y p=y 0 → d p=d 0 →
    let G := grownMiddle g 3 p-3
    2*G≤p ∧ p≤4*G ∧ (p=2*G → p%8=0))
#check (scalar_legal_short_return_budget : ∀ (S p : Nat) (x y d g : Nat → Nat),
    0<S →
    (∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t)) →
    x p=x 0 → y p=y 0 → d p=d 0 →
    p≠2 ∧ (p=4 → grownMiddle g 3 p=4) ∧ (p=6 → grownMiddle g 3 p=5))
#print axioms P196.OriginalMotifScalarBoundaryReturnBudget.scalar_legal_return_width_budget
#print axioms P196.OriginalMotifScalarBoundaryReturnBudget.scalar_legal_short_return_budget
