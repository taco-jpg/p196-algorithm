import P196.Direct196Overflow.COneAOneG47FirstKImage
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
set_option autoImplicit false

example (t n m : Nat) (d : Nat → Nat) (qJ : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[7,1,4,9,4,9,3])
    (next : nextWidth (columnSum d n) n=m)
    (maps : ∀ i,i<m → nextColumns (columnSum d n) n i=qJ i)
    (six : qJ 6=6) (one : qJ 7=1) (nine : qJ 8=9) :
    columnSum d n 7=0 ∧ columnSum d n 8=9 ∧
    carry (columnSum d n) 7=0 ∧ carry (columnSum d n) (n-7)=0 ∧
    carry (columnSum d n) 8=0 ∧ carry (columnSum d n) (n-8)=1 ∧
    carry (columnSum d n) 9=0 ∧ carry (columnSum d n) (n-9)=1 :=
  Direct196Overflow.COneAOneG47FirstKImage.actual_first_k_image_nine t n m d qJ can head next maps six one nine
#print axioms Direct196Overflow.COneAOneG47FirstKImage.actual_first_k_image_nine
