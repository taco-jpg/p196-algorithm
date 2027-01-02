import P196.OriginalMotifScalarBoundaryModEleven
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarBoundaryModEleven
set_option autoImplicit false
#check (packed_middle_difference : ∀ (S L x y d : Nat),
  scalarPacked S (L+1) x y d =
    scalarPacked S L x y d+10^(S+L)*(9*y+d))
#check (packed_nine_balance : ∀ (S L x y d : Nat),
  9*scalarPacked S L x y d+10^S*d =
    10^(S+L)*(9*y+d)+9*x)
#check (packed_adjacent_mod11 : ∀ (S L x y d : Nat),
  scalarPacked S L x y d %11=0 →
  scalarPacked S (L+1) x y d %11=0 →
  (9*y+d)%11=0 ∧ (9*x)%11=(10^S*d)%11)
#check (scalar_legal_path_mod11 : ∀ (S : Nat) (x y d g : Nat → Nat),
  0<S → (∀ t, LegalScalarBoundary S (x t) (y t) (d t)
    (x (t+1)) (y (t+1)) (d (t+1)) (g t)) →
  ∀ t : Nat, 6≤t →
  (9*y t+d t)%11=0 ∧ (9*x t)%11=(10^S*d t)%11)
#check (scalar_legal_cycle_mod11 : ∀ (S p : Nat) (x y d g : Nat → Nat),
  0<S → 0<p → (∀ i, i<p → LegalScalarBoundary S (x i) (y i) (d i)
    (x ((i+1)%p)) (y ((i+1)%p)) (d ((i+1)%p)) (g i)) →
  ∀ i, i<p → (9*y i+d i)%11=0 ∧ (9*x i)%11=(10^S*d i)%11)
#check (scalar_legal_cycle_residues : ∀ (S p : Nat) (x y d g : Nat → Nat),
  0<S → 0<p → (∀ i, i<p → LegalScalarBoundary S (x i) (y i) (d i)
    (x ((i+1)%p)) (y ((i+1)%p)) (d ((i+1)%p)) (g i)) →
  ∀ i, i<p → y i%11=(if d i=3 then 7 else 3) ∧
    x i%11=(if S%2=0 then 11-y i%11 else y i%11))
#print axioms P196.OriginalMotifScalarBoundaryModEleven.packed_middle_difference
#print axioms P196.OriginalMotifScalarBoundaryModEleven.packed_nine_balance
#print axioms P196.OriginalMotifScalarBoundaryModEleven.packed_adjacent_mod11
#print axioms P196.OriginalMotifScalarBoundaryModEleven.scalar_legal_path_mod11
#print axioms P196.OriginalMotifScalarBoundaryModEleven.scalar_legal_cycle_mod11
#print axioms P196.OriginalMotifScalarBoundaryModEleven.scalar_legal_cycle_residues
