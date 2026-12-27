import P196Research82.Source35RetainedA17FirstBitZero

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open P196Research82.Source35OriginalRowIdentification

set_option autoImplicit false
set_option Elab.async false

example
    (p : Nat → Nat) (K w : Nat) (ha : Admissible K p)
    (hK : 4 ≤ K) (hw : w≤1)
    (hp : wordPrefix (nextColumns p K) 4 = [10,13,15,9*w]) :
    carry p K=0 ∧ wordPrefix p 4=[5,6,17,9+5*w] ∧
    wordPrefix (carry p) 5=[0,0,0,1,1] ∧
    wordPrefix (fun i => carry p (K-i)) 5=[0,0,1,1,1-w] := by
  exact P196Research82.Source35RetainedA17FirstBitZero.incoming_ten_thirteen_fifteen_nine_bit
    p K w ha hK hw hp

example
    (p : Nat → Nat) (K w : Nat) (ha : Admissible K p)
    (hK : 4 ≤ K) (hw : w≤1)
    (hp : wordPrefix (nextColumns p K) 4 = [5,6,17,9+5*w]) :
    carry p K=0 ∧ wordPrefix p 4=[2,13,8,4+3*w] ∧
    wordPrefix (carry p) 5=[0,0,1,0,0] ∧
    wordPrefix (fun i => carry p (K-i)) 5=[0,1,0,0,1-w] := by
  exact P196Research82.Source35RetainedA17FirstBitZero.incoming_five_six_seventeen_nine_bit
    p K w ha hK hw hp

example
    (p : Nat → Nat) (K w : Nat) (ha : Admissible K p)
    (hK : 4 ≤ K) (hw : w≤1)
    (hp : wordPrefix (nextColumns p K) 4 = [2,13,8,4+3*w]) :
    carry p K=0 ∧ wordPrefix p 4=[1,6,14,1+2*w] ∧
    wordPrefix (carry p) 5=[0,0,0,1,0] ∧
    wordPrefix (fun i => carry p (K-i)) 5=[0,0,1,0,1-w] := by
  exact P196Research82.Source35RetainedA17FirstBitZero.incoming_two_thirteen_eight_four_bit
    p K w ha hK hw hp

example
    (s W w : Nat) (r : Nat → Nat) (hs : 4 ≤ s) (hW : 5 ≤ W)
    (hr : Canonical (orbit 196 s) r W) (hw : w≤1)
    (hp : wordPrefix (columnSum r W) 4=[10,13,15,9*w]) : False := by
  exact P196Research82.Source35RetainedA17FirstBitZero.actual_ten_thirteen_fifteen_nine_bit_false
    s W w r hs hW hr hw hp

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
    (((Canonical ( orbit 196 ( t - 14 ) ) z L) ∧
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
      (u=1 → v=1) ∧ u≤v) ∧ u=0 := by
  exact P196Research82.Source35RetainedA17FirstBitZero.same_retained_source35_first_bit_zero
    t L q z dy dx r u v w H ht hOld
#print axioms P196Research82.Source35RetainedA17FirstBitZero.incoming_ten_thirteen_fifteen_nine_bit
#print axioms P196Research82.Source35RetainedA17FirstBitZero.incoming_five_six_seventeen_nine_bit
#print axioms P196Research82.Source35RetainedA17FirstBitZero.incoming_two_thirteen_eight_four_bit
#print axioms P196Research82.Source35RetainedA17FirstBitZero.actual_ten_thirteen_fifteen_nine_bit_false
#print axioms P196Research82.Source35RetainedA17FirstBitZero.same_retained_source35_first_bit_zero
