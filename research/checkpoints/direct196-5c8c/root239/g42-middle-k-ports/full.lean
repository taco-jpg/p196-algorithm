import P196.Direct196Overflow.COneAOneG42MiddleKPorts
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneG42MiddleKPorts
set_option autoImplicit false

example (k8 l8 m7 m8 v7 v8 : Nat) :
    Direct196Overflow.COneAOneG42MiddleKPorts.MiddlePortCases k8 l8 m7 m8 v7 v8 ↔
    ((k8=0 ∧ l8=9 ∧ m7=7 ∧ m8=2 ∧ v7=3 ∧ v8=11) ∨
  (k8=0 ∧ l8=9 ∧ m7=7 ∧ m8=11 ∧ v7=3 ∧ v8=15) ∨
  (k8=0 ∧ l8=9 ∧ m7=16 ∧ m8=2 ∧ v7=8 ∧ v8=1) ∨
  (k8=0 ∧ l8=9 ∧ m7=16 ∧ m8=11 ∧ v7=8 ∧ v8=5) ∨
  (k8=2 ∧ l8=10 ∧ m7=7 ∧ m8=3 ∧ v7=3 ∧ v8=11) ∨
  (k8=2 ∧ l8=10 ∧ m7=7 ∧ m8=12 ∧ v7=3 ∧ v8=16) ∨
  (k8=2 ∧ l8=10 ∧ m7=16 ∧ m8=3 ∧ v7=8 ∧ v8=1) ∨
  (k8=2 ∧ l8=10 ∧ m7=16 ∧ m8=12 ∧ v7=8 ∧ v8=6)) := Iff.rfl
#print axioms Direct196Overflow.COneAOneG42MiddleKPorts.MiddlePortCases

example (k l m v : Nat → Nat) (L M V : Nat) :
    Direct196Overflow.COneAOneG42MiddleKPorts.MiddlePortsAt k l m v L M V ↔
    (l 7=16 ∧ (l 8=9 ∨ l 8=10) ∧
  carry l 7=1 ∧ carry l (L-7)=1 ∧
  carry l 8=1 ∧ carry l (L-8)=1 ∧
  carry l 9=1 ∧ carry l (L-9)=1 ∧
  carry m 7=1 ∧ carry m 8=m 7/10 ∧
  carry m (M-7)=m 7/10 ∧
  carry m 9=m 8/10 ∧ carry m (M-8)=m 8/10 ∧
  carry v 7=0 ∧ carry v 8=0 ∧ carry v (V-7)=0 ∧
  carry v (V-8)+m 7/10=1 ∧
  carry v 9=carry v (V-8) ∧ carry v (V-9)=m 8%2 ∧
  MiddlePortCases (k 8) (l 8) (m 7) (m 8) (v 7) (v 8)) := Iff.rfl
#print axioms Direct196Overflow.COneAOneG42MiddleKPorts.MiddlePortsAt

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
        (columnSum m M) (columnSum v V) L M V :=
  Direct196Overflow.COneAOneG42MiddleKPorts.actual_middle_k_ports t n d can head fourteen small
#print axioms Direct196Overflow.COneAOneG42MiddleKPorts.actual_middle_k_ports
