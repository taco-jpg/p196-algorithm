import P196.Direct196Overflow.COneAOneG42MiddleKNext
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneG42MiddleKPorts
open Direct196Overflow.COneAOneG42MiddleKNext
set_option autoImplicit false

example (k l m : Nat → Nat) (n : Nat) :
    Direct196Overflow.COneAOneG42MiddleKNext.MiddleNextBounds k l m n =
    (11≤n ∧ l 9≤m 8%10+10 ∧ k 9≤2*(m 8%10)+2 ∧
  nextColumns k n 9≤4*(m 8%10)+5 ∧
  (m 8=2 → nextColumns k n 9≤12) ∧
  (m 8=3 → nextColumns k n 9≤16) ∧
  (m 8=11 → nextColumns k n 9≤9) ∧
  (m 8=12 → nextColumns k n 9≤13) ∧
  (k 8=0 → nextColumns k n 9≤12) ∧
  nextColumns k n 9≤16) := by rfl

example (t n : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 7=[7,1,4,9,2,1,18])
    (fourteen : columnSum d n 7=14)
    (small : columnSum d n 8=0 ∨ columnSum d n 8=2) :
    10≤n ∧ 13≤t ∧
    ∃ (l m v : Nat → Nat) (L M V : Nat),
      Canonical (orbit 196 (t-1)) l L ∧
      Canonical (orbit 196 (t-2)) m M ∧
      Canonical (orbit 196 (t-3)) v V ∧
      nextWidth (columnSum l L) L=n ∧
      nextWidth (columnSum m M) M=L ∧
      nextWidth (columnSum v V) V=M ∧
      (∀ i,i<n → nextColumns (columnSum l L) L i=columnSum d n i) ∧
      (∀ i,i<L → nextColumns (columnSum m M) M i=columnSum l L i) ∧
      (∀ i,i<M → nextColumns (columnSum v V) V i=columnSum m M i) ∧
      L=n ∧ M+1=L ∧ V=M ∧
      wordPrefix (columnSum l L) 7=[3,10,11,14,0,10,18] ∧
      wordPrefix (columnSum m M) 7=[12,7,4,9,10,18,18] ∧
      wordPrefix (columnSum v V) 7=[6,3,12,4,5,9,9] ∧
      carry (columnSum l L) L=0 ∧
      carry (columnSum m M) M=1 ∧
      carry (columnSum v V) V=0 ∧
      MiddlePortsAt (columnSum d n) (columnSum l L)
        (columnSum m M) (columnSum v V) L M V ∧
      MiddleNextBounds (columnSum d n) (columnSum l L) (columnSum m M) n :=
  Direct196Overflow.COneAOneG42MiddleKNext.actual_middle_k_next_bounds t n d can head fourteen small

#print axioms Direct196Overflow.COneAOneG42MiddleKNext.MiddleNextBounds
#print axioms Direct196Overflow.COneAOneG42MiddleKNext.actual_middle_k_next_bounds
