import P196Research82.Source35RetainedA17OrderedBits

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196Research82.Source35OriginalRowIdentification

set_option autoImplicit false
set_option Elab.async false

example
    (a : Nat → Nat) (K : Nat) (ha : Admissible K a) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns a K) 4 = [10,13,6,0]) : False := by
  exact P196Research82.Source35RetainedA17OrderedBits.incoming_ten_thirteen_six_zero_false
    a K ha hK hp

example
    (s W : Nat) (r : Nat → Nat) (hs : 0 < s) (hW : 5 ≤ W)
    (hr : Canonical (orbit 196 s) r W)
    (hp : wordPrefix (columnSum r W) 4 = [10,13,6,0]) : False := by
  exact P196Research82.Source35RetainedA17OrderedBits.actual_ten_thirteen_six_zero_false
    s W r hs hW hr hp

example
    (t L : Nat) (q z dy dx r : Nat → Nat) (u v w H : Nat)
    (ht : 110 ≤ t)
    (hOld : ((Canonical ( orbit 196 ( t - 14 ) ) z L) ∧
    (carry ( columnSum z L ) L = 0) ∧
    (nextWidth ( columnSum z L ) L = L) ∧
    (wordPrefix ( columnSum z L ) 4 = [ 5 , 2 , 2 , 6 ]) ∧
    (wordPrefix ( carry ( columnSum z L ) ) 5 = [ 0 , 0 , 0 , 0 , 0 ]) ∧
    (wordPrefix ( fun i => carry ( columnSum z L ) ( L - i ) ) 5 = [ 0 , 0 , 0 , 0 , 0 ]) ∧
    (( ∀ i , ( i < L → output ( columnSum z L ) i = q i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum z L ) L i = columnSum q L i ) )) ∧
    (Canonical ( orbit 196 ( t - 15 ) ) dy L) ∧
    (carry ( columnSum dy L ) L = 0) ∧
    (nextWidth ( columnSum dy L ) L = L) ∧
    (wordPrefix ( columnSum dy L ) 4 = [ 2 , 11 , 0 , 13 ]) ∧
    (wordPrefix ( carry ( columnSum dy L ) ) 5 = [ 0 , 0 , 1 , 0 , 1 ]) ∧
    (wordPrefix ( fun i => carry ( columnSum dy L ) ( L - i ) ) 5 = [ 0 , 1 , 0 , 1 , 0 ]) ∧
    (( ∀ i , ( i < L → output ( columnSum dy L ) i = z i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum dy L ) L i = columnSum z L i ) )) ∧
    (Canonical ( orbit 196 ( t - 16 ) ) dx L) ∧
    (carry ( columnSum dx L ) L = 0) ∧
    (nextWidth ( columnSum dx L ) L = L) ∧
    (wordPrefix ( columnSum dx L ) 4 = [ 1 , 5 , 10 , 6 ]) ∧
    (wordPrefix ( carry ( columnSum dx L ) ) 5 = [ 0 , 0 , 0 , 1 , 0 ]) ∧
    (wordPrefix ( fun i => carry ( columnSum dx L ) ( L - i ) ) 5 = [ 0 , 0 , 1 , 0 , 0 ]) ∧
    (( ∀ i , ( i < L → output ( columnSum dx L ) i = dy i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum dx L ) L i = columnSum dy L i ) )) ∧
    (Canonical ( orbit 196 ( t - 17 ) ) r ( L - 1 )) ∧
    (carry ( columnSum r ( L - 1 ) ) ( L - 1 ) = 1) ∧
    (nextWidth ( columnSum r ( L - 1 ) ) ( L - 1 ) = L) ∧
    (wordPrefix ( columnSum r ( L - 1 ) ) 4 = [ 10 , 4 + 9 * u , 6 + 9 * v , 9 * w ]) ∧
    (wordPrefix ( carry ( columnSum r ( L - 1 ) ) ) 5 = [ 0 , 1 , u , v , w ]) ∧
    (wordPrefix ( fun i => carry ( columnSum r ( L - 1 ) ) ( ( L - 1 ) - i ) ) 5 = [ 1 , u , v , w , H ]) ∧
    (( ∀ i , ( i < L → extended ( columnSum r ( L - 1 ) ) ( L - 1 ) i = dx i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum r ( L - 1 ) ) ( L - 1 ) i = columnSum dx L i ) )) ∧
    (u ≤ 1) ∧
    (v ≤ 1) ∧
    (w ≤ 1) ∧
    (H ≤ 1) ∧
    (w ≤ v) ∧
    (( w = 1 → H = 1 ))

)) :
    ((Canonical ( orbit 196 ( t - 14 ) ) z L) ∧
    (carry ( columnSum z L ) L = 0) ∧
    (nextWidth ( columnSum z L ) L = L) ∧
    (wordPrefix ( columnSum z L ) 4 = [ 5 , 2 , 2 , 6 ]) ∧
    (wordPrefix ( carry ( columnSum z L ) ) 5 = [ 0 , 0 , 0 , 0 , 0 ]) ∧
    (wordPrefix ( fun i => carry ( columnSum z L ) ( L - i ) ) 5 = [ 0 , 0 , 0 , 0 , 0 ]) ∧
    (( ∀ i , ( i < L → output ( columnSum z L ) i = q i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum z L ) L i = columnSum q L i ) )) ∧
    (Canonical ( orbit 196 ( t - 15 ) ) dy L) ∧
    (carry ( columnSum dy L ) L = 0) ∧
    (nextWidth ( columnSum dy L ) L = L) ∧
    (wordPrefix ( columnSum dy L ) 4 = [ 2 , 11 , 0 , 13 ]) ∧
    (wordPrefix ( carry ( columnSum dy L ) ) 5 = [ 0 , 0 , 1 , 0 , 1 ]) ∧
    (wordPrefix ( fun i => carry ( columnSum dy L ) ( L - i ) ) 5 = [ 0 , 1 , 0 , 1 , 0 ]) ∧
    (( ∀ i , ( i < L → output ( columnSum dy L ) i = z i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum dy L ) L i = columnSum z L i ) )) ∧
    (Canonical ( orbit 196 ( t - 16 ) ) dx L) ∧
    (carry ( columnSum dx L ) L = 0) ∧
    (nextWidth ( columnSum dx L ) L = L) ∧
    (wordPrefix ( columnSum dx L ) 4 = [ 1 , 5 , 10 , 6 ]) ∧
    (wordPrefix ( carry ( columnSum dx L ) ) 5 = [ 0 , 0 , 0 , 1 , 0 ]) ∧
    (wordPrefix ( fun i => carry ( columnSum dx L ) ( L - i ) ) 5 = [ 0 , 0 , 1 , 0 , 0 ]) ∧
    (( ∀ i , ( i < L → output ( columnSum dx L ) i = dy i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum dx L ) L i = columnSum dy L i ) )) ∧
    (Canonical ( orbit 196 ( t - 17 ) ) r ( L - 1 )) ∧
    (carry ( columnSum r ( L - 1 ) ) ( L - 1 ) = 1) ∧
    (nextWidth ( columnSum r ( L - 1 ) ) ( L - 1 ) = L) ∧
    (wordPrefix ( columnSum r ( L - 1 ) ) 4 = [ 10 , 4 + 9 * u , 6 + 9 * v , 9 * w ]) ∧
    (wordPrefix ( carry ( columnSum r ( L - 1 ) ) ) 5 = [ 0 , 1 , u , v , w ]) ∧
    (wordPrefix ( fun i => carry ( columnSum r ( L - 1 ) ) ( ( L - 1 ) - i ) ) 5 = [ 1 , u , v , w , H ]) ∧
    (( ∀ i , ( i < L → extended ( columnSum r ( L - 1 ) ) ( L - 1 ) i = dx i ) )) ∧
    (( ∀ i , ( i < L → nextColumns ( columnSum r ( L - 1 ) ) ( L - 1 ) i = columnSum dx L i ) )) ∧
    (u ≤ 1) ∧
    (v ≤ 1) ∧
    (w ≤ 1) ∧
    (H ≤ 1) ∧
    (w ≤ v) ∧
    (( w = 1 → H = 1 ))

) ∧
      (u=1 → v=1) ∧ u ≤ v := by
  exact P196Research82.Source35RetainedA17OrderedBits.same_retained_source35_ordered_bits
    t L q z dy dx r u v w H ht hOld
#print axioms P196Research82.Source35RetainedA17OrderedBits.incoming_ten_thirteen_six_zero_false
#print axioms P196Research82.Source35RetainedA17OrderedBits.actual_ten_thirteen_six_zero_false
#print axioms P196Research82.Source35RetainedA17OrderedBits.same_retained_source35_ordered_bits
