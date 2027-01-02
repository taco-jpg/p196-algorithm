import P196.OriginalMotifScalarPackedColumns
open DecimalDigits FoldedDecimal DecimalQuantitativeMass
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarPackedColumns
set_option autoImplicit false
example (S L x y d x' y' d' g : Nat)
    (hS : 0<S) (h : LegalScalarBoundary S x y d x' y' d' g) :
    let W := S+L+S
    let q := columnSum (scalarPackedDigits S L x y d) W
    let e' := scalarPackedDigits S (L+g) x' y' d'
    carry q W=g ∧ (∀ i, i<W → output q i=e' i) ∧
      (g=1 → e' W=1) :=
  packed_legal_edge_columns S L x y d x' y' d' g hS h
example (S L x y d i : Nat) (hl : S≤i) (hu : i<S+L) :
    columnSum (scalarPackedDigits S L x y d) (S+L+S) i=2*d :=
  packed_middle_column S L x y d i hl hu
example (S M x y d i : Nat) (hM : 7≤M) (hi : i≤S+1) :
    scalarPackedDigits S M x y d i=(if i<S then x/10^i%10 else d) ∧
    scalarPackedDigits S M x y d (S+M+S-1-i)=
      (if i<S then y/10^(S-1-i)%10 else d) :=
  packed_outer_pair S M x y d i hM hi
#print axioms P196.OriginalMotifScalarPackedColumns.packed_legal_edge_columns
#print axioms P196.OriginalMotifScalarPackedColumns.packed_middle_column
#print axioms P196.OriginalMotifScalarPackedColumns.packed_outer_pair
