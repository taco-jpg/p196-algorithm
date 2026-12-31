import P196.Actual196FirstGrowingFifteenEThreeNinthScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open SevenColumn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FirstGrowingFifteenEThreeNinthScalar

example
    (A B p x z r y n q : Nat)
    (hB : 1≤B) (hB8 : B≤8)
    (hp : p<2) (hx : x<19) (hz : z<2) (hr : r<2)
    (hy : y≤18)
    (hprevious : carry (A+9*p) z=p)
    (hem : A+B=lowDigit x p+lowDigit (A+9*p) z)
    (hreverse : carry x r=z)
    (hnext : q=lowDigit y (carry x p)+lowDigit x r)
    (hnextReverse : carry y n=r) :
    x=B+9*z ∧ carry x p=z ∧ B-1≤q ∧
      (q=0 → B=1 ∧ z=1 ∧ x=10 ∧ y=9 ∧ r=0 ∧ n=0) := by
  exact Actual196FirstGrowingFifteenEThreeNinthScalar.e_three_head_ninth_fields A B p x z r y n q hB hB8 hp hx hz hr hy hprevious hem hreverse hnext hnextReverse

example
    (q j i qr jr jn ir : Nat)
    (hqr : qr<2) (hjr : jr<2) (hjn : jn<2) (hir : ir<2)
    (hQJ : j=lowDigit q 0+lowDigit 7 qr)
    (hJI : i=lowDigit j 1+lowDigit 12 jr)
    (hJreverse : carry j jn=jr) (hIreverse : carry i ir=1) :
    9≤i ∧ i≤11 ∧
      ((j=i-3 ∧ jr=0 ∧ 7≤j ∧ j≤8) ∨
       (j=i+6 ∧ jr=1 ∧ 15≤j ∧ j≤17)) := by
  exact Actual196FirstGrowingFifteenEThreeNinthScalar.e_three_ten_ninth_fields q j i qr jr jn ir hqr hjr hjn hir hQJ hJI hJreverse hIreverse

example
    (q j i qr qn jr jn ir : Nat)
    (hq : 1≤q) (hq18 : q≤18)
    (hqr : qr<2) (hqn : qn<2) (hjr : jr<2) (hjn : jn<2)
    (hQreverse : carry q qn=qr)
    (hQJ : j=lowDigit q 0+lowDigit 8 qr)
    (hJI : i=lowDigit j 1+lowDigit 13 jr)
    (hJreverse : carry j jn=jr) (hIreverse : carry i ir=0) :
    9≤j ∧ j≤14 ∧ q=j-8+9*qr ∧ 3≤i ∧ i≤9 ∧
      ((j=9 ∧ i=3+jr) ∨
       (10≤j ∧ jr=1 ∧ i=j-5)) := by
  exact Actual196FirstGrowingFifteenEThreeNinthScalar.e_three_eleven_ninth_fields q j i qr qn jr jn ir hq hq18 hqr hqn hjr hjn hQreverse hQJ hJI hJreverse hIreverse

example
    (i h g ir hr gr oldgr : Nat)
    (hi9 : 9≤i) (hi11 : i≤11)
    (hir : ir<2) (hhr : hr<2) (hgr : gr<2)
    (hIreverse : carry i ir=1)
    (hIH : h=lowDigit i 1+lowDigit i ir)
    (hHG : g=lowDigit h 0+lowDigit h hr)
    (hGreverse : carry g gr=oldgr) :
    h≤4 ∧ g≤9 ∧
      ((i=9 ∧ ir=1 ∧ h=0) ∨
       (i=10 ∧ h=1+ir) ∨
       (i=11 ∧ h=3+ir)) ∧
      (oldgr=1 → i=11 ∧ ir=1 ∧ h=4 ∧ hr=1 ∧ g=9 ∧ gr=1) := by
  exact Actual196FirstGrowingFifteenEThreeNinthScalar.e_three_ten_nongrowing_ninth_fields i h g ir hr gr oldgr hi9 hi11 hir hhr hgr hIreverse hIH hHG hGreverse

#print axioms Actual196FirstGrowingFifteenEThreeNinthScalar.e_three_head_ninth_fields
#print axioms Actual196FirstGrowingFifteenEThreeNinthScalar.e_three_ten_ninth_fields
#print axioms Actual196FirstGrowingFifteenEThreeNinthScalar.e_three_eleven_ninth_fields
#print axioms Actual196FirstGrowingFifteenEThreeNinthScalar.e_three_ten_nongrowing_ninth_fields

#check @Actual196FirstGrowingFifteenEThreeNinthScalar.e_three_head_ninth_fields
#check @Actual196FirstGrowingFifteenEThreeNinthScalar.e_three_ten_ninth_fields
#check @Actual196FirstGrowingFifteenEThreeNinthScalar.e_three_eleven_ninth_fields
#check @Actual196FirstGrowingFifteenEThreeNinthScalar.e_three_ten_nongrowing_ninth_fields
