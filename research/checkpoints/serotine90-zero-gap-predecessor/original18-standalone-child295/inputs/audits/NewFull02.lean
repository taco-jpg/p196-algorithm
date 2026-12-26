import P196Research82.Source35RetainedDonorFifth

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196Research82.Source35OriginalRowIdentification
set_option autoImplicit false
set_option Elab.async false

example
    (T L e : Nat) (q z dy dx a : Nat → Nat) (u v w H : Nat)
    (hL : 6 ≤ L)
    (hRows : (
(Canonical ( orbit 196 ( T - 14 ) ) z L) ∧
    (carry ( columnSum z L ) L = 0) ∧
    (nextWidth ( columnSum z L ) L = L) ∧
    (wordPrefix ( columnSum z L ) 4 = [ 5 , 2 , 2 , 6 ]) ∧
    (wordPrefix ( carry ( columnSum z L ) ) 5 = [ 0 , 0 , 0 , 0 , 0 ]) ∧
    (wordPrefix ( fun i => carry ( columnSum z L ) ( L - i ) ) 5 = [ 0 , 0 , 0 , 0 , 0 ]) ∧
    (( ∀ i , ( i < L → output ( columnSum z L ) i = q i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum z L ) L i = columnSum q L i ) )) ∧
    (Canonical ( orbit 196 ( T - 15 ) ) dy L) ∧
    (carry ( columnSum dy L ) L = 0) ∧
    (nextWidth ( columnSum dy L ) L = L) ∧
    (wordPrefix ( columnSum dy L ) 4 = [ 2 , 11 , 0 , 13 ]) ∧
    (wordPrefix ( carry ( columnSum dy L ) ) 5 = [ 0 , 0 , 1 , 0 , 1 ]) ∧
    (wordPrefix ( fun i => carry ( columnSum dy L ) ( L - i ) ) 5 = [ 0 , 1 , 0 , 1 , 0 ]) ∧
    (( ∀ i , ( i < L → output ( columnSum dy L ) i = z i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum dy L ) L i = columnSum z L i ) )) ∧
    (Canonical ( orbit 196 ( T - 16 ) ) dx L) ∧
    (carry ( columnSum dx L ) L = 0) ∧
    (nextWidth ( columnSum dx L ) L = L) ∧
    (wordPrefix ( columnSum dx L ) 4 = [ 1 , 5 , 10 , 6 ]) ∧
    (wordPrefix ( carry ( columnSum dx L ) ) 5 = [ 0 , 0 , 0 , 1 , 0 ]) ∧
    (wordPrefix ( fun i => carry ( columnSum dx L ) ( L - i ) ) 5 = [ 0 , 0 , 1 , 0 , 0 ]) ∧
    (( ∀ i , ( i < L → output ( columnSum dx L ) i = dy i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum dx L ) L i = columnSum dy L i ) )) ∧
    (Canonical ( orbit 196 ( T - 17 ) ) a ( L - 1 )) ∧
    (carry ( columnSum a ( L - 1 ) ) ( L - 1 ) = 1) ∧
    (nextWidth ( columnSum a ( L - 1 ) ) ( L - 1 ) = L) ∧
    (wordPrefix ( columnSum a ( L - 1 ) ) 4 = [ 10 , 4 + 9 * u , 6 + 9 * v , 9 * w ]) ∧
    (wordPrefix ( carry ( columnSum a ( L - 1 ) ) ) 5 = [ 0 , 1 , u , v , w ]) ∧
    (wordPrefix ( fun i => carry ( columnSum a ( L - 1 ) ) ( ( L - 1 ) - i ) ) 5 = [ 1 , u , v , w , H ]) ∧
    (( ∀ i , ( i < L → extended ( columnSum a ( L - 1 ) ) ( L - 1 ) i = dx i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum a ( L - 1 ) ) ( L - 1 ) i = columnSum dx L i ) )) ∧
    (u ≤ 1) ∧
    (v ≤ 1) ∧
    (w ≤ 1) ∧
    (H ≤ 1) ∧
    (w ≤ v) ∧
    (( w = 1 → H = 1 ))
    ))
    (he : e ≤ 1) (hq4 : columnSum q L 4 = 2+9*e)
    (hwOne : w = 1) :
    (
(Canonical ( orbit 196 ( T - 14 ) ) z L) ∧
    (carry ( columnSum z L ) L = 0) ∧
    (nextWidth ( columnSum z L ) L = L) ∧
    (wordPrefix ( columnSum z L ) 4 = [ 5 , 2 , 2 , 6 ]) ∧
    (wordPrefix ( carry ( columnSum z L ) ) 5 = [ 0 , 0 , 0 , 0 , 0 ]) ∧
    (wordPrefix ( fun i => carry ( columnSum z L ) ( L - i ) ) 5 = [ 0 , 0 , 0 , 0 , 0 ]) ∧
    (( ∀ i , ( i < L → output ( columnSum z L ) i = q i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum z L ) L i = columnSum q L i ) )) ∧
    (Canonical ( orbit 196 ( T - 15 ) ) dy L) ∧
    (carry ( columnSum dy L ) L = 0) ∧
    (nextWidth ( columnSum dy L ) L = L) ∧
    (wordPrefix ( columnSum dy L ) 4 = [ 2 , 11 , 0 , 13 ]) ∧
    (wordPrefix ( carry ( columnSum dy L ) ) 5 = [ 0 , 0 , 1 , 0 , 1 ]) ∧
    (wordPrefix ( fun i => carry ( columnSum dy L ) ( L - i ) ) 5 = [ 0 , 1 , 0 , 1 , 0 ]) ∧
    (( ∀ i , ( i < L → output ( columnSum dy L ) i = z i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum dy L ) L i = columnSum z L i ) )) ∧
    (Canonical ( orbit 196 ( T - 16 ) ) dx L) ∧
    (carry ( columnSum dx L ) L = 0) ∧
    (nextWidth ( columnSum dx L ) L = L) ∧
    (wordPrefix ( columnSum dx L ) 4 = [ 1 , 5 , 10 , 6 ]) ∧
    (wordPrefix ( carry ( columnSum dx L ) ) 5 = [ 0 , 0 , 0 , 1 , 0 ]) ∧
    (wordPrefix ( fun i => carry ( columnSum dx L ) ( L - i ) ) 5 = [ 0 , 0 , 1 , 0 , 0 ]) ∧
    (( ∀ i , ( i < L → output ( columnSum dx L ) i = dy i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum dx L ) L i = columnSum dy L i ) )) ∧
    (Canonical ( orbit 196 ( T - 17 ) ) a ( L - 1 )) ∧
    (carry ( columnSum a ( L - 1 ) ) ( L - 1 ) = 1) ∧
    (nextWidth ( columnSum a ( L - 1 ) ) ( L - 1 ) = L) ∧
    (wordPrefix ( columnSum a ( L - 1 ) ) 4 = [ 10 , 4 + 9 * u , 6 + 9 * v , 9 * w ]) ∧
    (wordPrefix ( carry ( columnSum a ( L - 1 ) ) ) 5 = [ 0 , 1 , u , v , w ]) ∧
    (wordPrefix ( fun i => carry ( columnSum a ( L - 1 ) ) ( ( L - 1 ) - i ) ) 5 = [ 1 , u , v , w , H ]) ∧
    (( ∀ i , ( i < L → extended ( columnSum a ( L - 1 ) ) ( L - 1 ) i = dx i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum a ( L - 1 ) ) ( L - 1 ) i = columnSum dx L i ) )) ∧
    (u ≤ 1) ∧
    (v ≤ 1) ∧
    (w ≤ 1) ∧
    (H ≤ 1) ∧
    (w ≤ v) ∧
    (( w = 1 → H = 1 ))
    ) ∧
    columnSum z L 4 = 1+4*e ∧
    carry (columnSum z L) 5 = 0 ∧
    carry (columnSum z L) (L-5) = e ∧
    columnSum dy L 4 = 2*e ∧
    carry (columnSum dy L) 5 = 0 ∧
    carry (columnSum dy L) (L-5) = 0 ∧
    columnSum dx L 4 = e ∧
    carry (columnSum dx L) 5 = 0 ∧
    carry (columnSum dx L) (L-5) = 0 ∧
    columnSum a (L-1) 4 = 9+e ∧
    carry (columnSum a (L-1)) 5 = 1 ∧
    (e = 0 → carry (columnSum a (L-1)) ((L-1)-5) = 1) := by
  exact P196Research82.Source35RetainedDonorFifth.same_retained_donor_fifth
    T L e q z dy dx a u v w H hL hRows he hq4 hwOne

#print axioms P196Research82.Source35RetainedDonorFifth.same_retained_donor_fifth
