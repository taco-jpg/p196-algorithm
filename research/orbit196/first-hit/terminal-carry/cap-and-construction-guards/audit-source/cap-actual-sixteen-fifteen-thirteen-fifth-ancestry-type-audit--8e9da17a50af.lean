import P196.CapActualSixteenFifteenThirteenFifthAncestry
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (NoOverflow OverflowTail)
open CapActualSixteenFifteenThirteenFifthAncestry
set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualSixteenFifteenThirteenFifthAncestry.actual_sixteen_fifteen_thirteen_seventeen_fifth_ancestry
example
    (t L z c : Nat) (f : Nat → Nat) (hL : 5≤L) (hz : z<2) (hc : c<2)
    (hf : Canonical (orbit 196 t) f L)
    (hp : wordPrefix (columnSum f L) 5=[16,15,13,17,2+5*z+9*c]) :
    z=0 ∧ c=0 ∧ 5≤t ∧ 11≤L ∧
    ∃ b K d M r N s H,
      Canonical (orbit 196 (t-1)) b K ∧ K=L ∧
      nextWidth (columnSum b K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum b K) K i=columnSum f L i) ∧
      DecimalDigits.carry (columnSum b K) K=0 ∧
      wordPrefix (columnSum b K) 5=[8,7,16,18,0] ∧
      NoOverflow [16,15,13,17] (wordPrefix (columnSum b K) 4) 0 0 ∧
      Canonical (orbit 196 ((t-1)-1)) d M ∧ M=K ∧
      nextWidth (columnSum d M) M=K ∧
      (∀ i, i<K → nextColumns (columnSum d M) M i=columnSum b K i) ∧
      DecimalDigits.carry (columnSum d M) M=0 ∧
      wordPrefix (columnSum d M) 5=[4,3,18,8,10] ∧
      NoOverflow [8,7,16,18] (wordPrefix (columnSum d M) 4) 0 0 ∧
      Canonical (orbit 196 (((t-1)-1)-1)) r N ∧ 10≤N ∧ N+1=M ∧
      nextWidth (columnSum r N) N=M ∧
      (∀ i, i<M → nextColumns (columnSum r N) N i=columnSum d M i) ∧
      DecimalDigits.carry (columnSum r N) N=1 ∧
      wordPrefix (columnSum r N) 5=[13,9,8,0,9] ∧
      OverflowTail [3,18,8] (segment (columnSum r N) 1 3) 13 1 1 ∧
      Canonical (orbit 196 ((((t-1)-1)-1)-1)) s H ∧ H=N ∧
      nextWidth (columnSum s H) H=N ∧
      (∀ i, i<N → nextColumns (columnSum s H) H i=columnSum r N i) ∧
      DecimalDigits.carry (columnSum s H) H=0 ∧
      wordPrefix (columnSum s H) 5=[6,14,13,9,14] ∧
      NoOverflow [13,9,8,0] (wordPrefix (columnSum s H) 4) 0 0 ∧
      DecimalDigits.carry (columnSum b K) (K-5)=1 ∧
      DecimalDigits.carry (columnSum d M) (M-5)=0 ∧
      DecimalDigits.carry (columnSum r N) (N-4)=1 ∧
      DecimalDigits.carry (columnSum s H) (H-5)=0 :=
  CapActualSixteenFifteenThirteenFifthAncestry.actual_sixteen_fifteen_thirteen_seventeen_fifth_ancestry t L z c f hL hz hc hf hp
#print axioms CapActualSixteenFifteenThirteenFifthAncestry.actual_sixteen_fifteen_thirteen_seventeen_fifth_ancestry

#check @CapActualSixteenFifteenThirteenFifthAncestry.actual_sixteen_fifteen_thirteen_seventeen_fifth_ancestry
