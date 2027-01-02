
import P196.OriginalMotifScalarBoundarySixClock
open P196.OriginalMotifScalarBoundaryLift P196.OriginalMotifScalarBoundarySixClock
#check (packed_middle_growth_mod9 : ∀ (S L G x y d : Nat),
    scalarPacked S (L+G) x y d%9=(scalarPacked S L x y d+d*G)%9)
#check (scalar_legal_six_multiple_gain_mod3 : ∀ (S p : Nat) (x y d g : Nat → Nat),
    0<S → 0<p → p%6=0 →
    (∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t)) →
    x p=x 0 → y p=y 0 → d p=d 0 → (grownMiddle g 3 p-3)%3=0)
#check (scalar_legal_six_multiple_short_budget : ∀ (S p : Nat) (x y d g : Nat → Nat),
    0<S →
    (∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t)) →
    x p=x 0 → y p=y 0 → d p=d 0 →
    p≠6 ∧ (p=12 → grownMiddle g 3 p=6) ∧
      (p=18 → grownMiddle g 3 p=9))
#print axioms P196.OriginalMotifScalarBoundarySixClock.packed_middle_growth_mod9
#print axioms P196.OriginalMotifScalarBoundarySixClock.scalar_legal_six_multiple_gain_mod3
#print axioms P196.OriginalMotifScalarBoundarySixClock.scalar_legal_six_multiple_short_budget
