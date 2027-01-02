import P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarBoundaryLift
set_option autoImplicit false
#check (liftBlockReverse : Nat → Nat → Nat)
#check (scalarRepunit : Nat → Nat)
#check (scalarPacked : Nat → Nat → Nat → Nat → Nat → Nat)
#check (scalar_packed_reverse : ∀ (S L x y d : Nat), 0<S → x<10^S →
  10^(S-1)≤y → y<10^S → d≤9 →
  Lychrel196.reverse10 (scalarPacked S L x y d) =
    scalarPacked S L (liftBlockReverse S y) (liftBlockReverse S x) d)
#check (LegalScalarBoundary : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop)
#check (scalar_packed_step : ∀ (S L x y d x' y' d' g : Nat), 0<S →
  LegalScalarBoundary S x y d x' y' d' g →
  Lychrel196.step (scalarPacked S L x y d) = scalarPacked S (L+g) x' y' d')
#check (scalar_packed_nonpalindrome : ∀ (S L x y d : Nat), 0<S → x<10^S →
  10^(S-1)≤y → y<10^S → d≤9 → x≠liftBlockReverse S y →
  ¬ Lychrel196.Palindrome (scalarPacked S L x y d))
#check (grownMiddle : (Nat → Nat) → Nat → Nat → Nat)
#check (scalar_legal_path_orbit : ∀ (S L : Nat) (x y d g : Nat → Nat),
  0<S → (∀ t, LegalScalarBoundary S (x t) (y t) (d t)
    (x (t+1)) (y (t+1)) (d (t+1)) (g t)) →
  ∀ t, Lychrel196.orbit (scalarPacked S L (x 0) (y 0) (d 0)) t =
    scalarPacked S (grownMiddle g L t) (x t) (y t) (d t))
#check (scalar_legal_path_lychrel : ∀ (S L : Nat) (x y d g : Nat → Nat),
  0<S → (∀ t, LegalScalarBoundary S (x t) (y t) (d t)
    (x (t+1)) (y (t+1)) (d (t+1)) (g t)) →
  (∀ t, x t≠liftBlockReverse S (y t)) →
  0<scalarPacked S L (x 0) (y 0) (d 0) ∧
    Lychrel196.IsLychrel (scalarPacked S L (x 0) (y 0) (d 0)))
#check (scalar_legal_cycle_lychrel : ∀ (S L p : Nat) (x y d g : Nat → Nat),
  0<S → 0<p →
  (∀ i, i<p → LegalScalarBoundary S (x i) (y i) (d i)
    (x ((i+1)%p)) (y ((i+1)%p)) (d ((i+1)%p)) (g i)) →
  (∀ i, i<p → x i≠liftBlockReverse S (y i)) →
  ∃ n : Nat, 0<n ∧ Lychrel196.IsLychrel n)
#print axioms P196.OriginalMotifScalarBoundaryLift.liftBlockReverse
#print axioms P196.OriginalMotifScalarBoundaryLift.scalarRepunit
#print axioms P196.OriginalMotifScalarBoundaryLift.scalarPacked
#print axioms P196.OriginalMotifScalarBoundaryLift.scalar_packed_reverse
#print axioms P196.OriginalMotifScalarBoundaryLift.LegalScalarBoundary
#print axioms P196.OriginalMotifScalarBoundaryLift.scalar_packed_step
#print axioms P196.OriginalMotifScalarBoundaryLift.scalar_packed_nonpalindrome
#print axioms P196.OriginalMotifScalarBoundaryLift.grownMiddle
#print axioms P196.OriginalMotifScalarBoundaryLift.scalar_legal_path_orbit
#print axioms P196.OriginalMotifScalarBoundaryLift.scalar_legal_path_lychrel
#print axioms P196.OriginalMotifScalarBoundaryLift.scalar_legal_cycle_lychrel

open DecimalDigits
open P196.OriginalMotifScalarBoundaryLift
#check (scalarPackedDigits : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
#check (scalar_packed_canonical : ∀ (S L x y d : Nat),
    0<S → x<10^S → 10^(S-1)≤y → y<10^S → d≤9 →
    Canonical (scalarPacked S L x y d) (scalarPackedDigits S L x y d) (S+L+S))
#check (scalar_packed_outer_column : ∀ (S L L' x y d i : Nat),
    3≤L → 3≤L' → i<3 →
    columnSum (scalarPackedDigits S L x y d) (S+L+S) i =
      columnSum (scalarPackedDigits S L' x y d) (S+L'+S) i)
#print axioms P196.OriginalMotifScalarBoundaryLift.scalarPackedDigits
#print axioms P196.OriginalMotifScalarBoundaryLift.scalar_packed_canonical
#print axioms P196.OriginalMotifScalarBoundaryLift.scalar_packed_outer_column
