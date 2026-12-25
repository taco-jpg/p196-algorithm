import P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

example
    (q a b p : Nat → Nat) (L j : Nat)
    (hq : Admissible L q) (ha : Admissible (L+1) a)
    (hb : Admissible (L+1) b) (hp : Admissible (L+1) p)
    (hgeom : L+1 = 2*j+14) (hj : 14 ≤ j)
    (hqG : carry q L = 1)
    (haNG : carry a (L+1) = 0) (hbNG : carry b (L+1) = 0)
    (hpNG : carry p (L+1) = 0)
    (hqa : ∀ i, i < L+1 → nextColumns q L i = a i)
    (hab : ∀ i, i < L+1 → nextColumns a (L+1) i = b i)
    (hbp : ∀ i, i < L+1 → nextColumns b (L+1) i = p i)
    (hpNine : p 1 = 9)
    (hhead : nextColumns p (L+1) 0 = 9 ∧
      nextColumns p (L+1) 1 = 9 ∧ nextColumns p (L+1) 2 = 10)
    (hNines : ∀ i, 3 ≤ i → i < j → nextColumns p (L+1) i = 9)
    (hTail : nextColumns p (L+1) j = 4 ∧
      ((nextColumns p (L+1) (j+1) = 8 ∧
        nextColumns p (L+1) (j+2) = 16) ∨
       (nextColumns p (L+1) (j+1) = 17 ∧
        (nextColumns p (L+1) (j+2) = 7 ∨
         nextColumns p (L+1) (j+2) = 16))) ∧
      nextColumns p (L+1) (j+3) = 5 ∧
      nextColumns p (L+1) (j+4) = 9 ∧
      nextColumns p (L+1) (j+5) = 13 ∧
      nextColumns p (L+1) (j+6) = 11) : False :=
  P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.four_predecessor_other_central_one_impossible
    q a b p L j hq ha hb hp hgeom hj hqG haNG hbNG hpNG hqa hab hbp hpNine hhead hNines hTail

#print axioms P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenOtherCentralOneSuffixCertificates.four_predecessor_other_central_one_impossible
