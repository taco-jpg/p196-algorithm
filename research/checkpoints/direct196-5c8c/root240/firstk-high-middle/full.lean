import P196.Direct196Overflow.COneAOneG47FirstKOlder
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneG47FirstKOlder
set_option autoImplicit false

example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[7,1,4,9,4,9,3])
    (zero : columnSum d n 7=0) (nine : columnSum d n 8=9)
    (high : 15≤columnSum d n 9) :
    13≤n ∧ 19≤t ∧
    ∃ (l m : Nat → Nat) (L M : Nat),
      Canonical (orbit 196 (t-1)) l L ∧
      Canonical (orbit 196 (t-2)) m M ∧
      nextWidth (columnSum l L) L=n ∧
      nextWidth (columnSum m M) M=L ∧
      (∀ i,i<n → nextColumns (columnSum l L) L i=columnSum d n i) ∧
      (∀ i,i<L → nextColumns (columnSum m M) M i=columnSum l L i) ∧
      L=n ∧ M+1=L ∧
      wordPrefix (columnSum l L) 7=[3,10,11,14,1,9,11] ∧
      wordPrefix (columnSum m M) 7 ∈ fastPrefixPredecessors [3,10,11,14,1,9,11] ∧
      columnSum m M 0=12 ∧ (columnSum m M 6=4 ∨ columnSum m M 6=13) ∧
      carry (columnSum l L) L=0 ∧ carry (columnSum m M) M=1 ∧
      columnSum l L 7=9 ∧ columnSum l L 8=14 ∧ columnSum l L 9=8 ∧
      carry (columnSum l L) 9=1 ∧ carry (columnSum l L) (L-9)=0 ∧
      ((columnSum m M 7=5 ∧ carry (columnSum m M) 8=0) ∨
       (columnSum m M 7=14 ∧ carry (columnSum m M) 8=1)) ∧
      columnSum m M 8=18 ∧ columnSum m M 9=9 ∧
      carry (columnSum m M) (M-8)=1 ∧
      carry (columnSum m M) (M-9)=0 ∧ carry (columnSum m M) (M-10)=0 ∧
      carry (columnSum m M) 9=1 ∧ carry (columnSum m M) 10=1 :=
  Direct196Overflow.COneAOneG47FirstKOlder.actual_first_k_high_middle_state t n d can head zero nine high

#print axioms Direct196Overflow.COneAOneG47FirstKOlder.actual_first_k_high_middle_state
