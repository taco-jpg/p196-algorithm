import P196.Actual196FirstGrowingFifteenEThreeEightFollowingScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

open SevenColumn
open Actual196FirstGrowingFifteenEThreeEightScalar
open Actual196FirstGrowingFifteenEThreeEightFollowingScalar

example
    (q j qr jr : Nat) (hjr : jr<2)
    (hq : q=j-8+9*qr)
    (hc : (j=9 ∧ 8=3+jr) ∨ (10≤j ∧ jr=1 ∧ 8=j-5)) :
    j=13 ∧ jr=1 ∧ q=5+9*qr := by
  exact Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_incoming_shape q j qr jr hjr hq hc

example
    (q x j i l a r s : Nat)
    (ha : a<2) (hr : r<2) (hs : s<2)
    (hq : q=5+9*a)
    (hQJ : j=lowDigit x l+lowDigit q r)
    (hJI : i=lowDigit j 1+lowDigit 13 (carry j s)) :
    j≤15 ∧ i≤12 := by
  exact Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_upper q x j i l a r s ha hr hs hq hQJ hJI

example
    (i h g f ir hr gr fr : Nat)
    (hi : i≤12) (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hIr : carry i ir=1)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGr : carry g gr=1)
    (hGF : f=lowDigit g 1+lowDigit g gr)
    (hFr : carry f fr=1) : False := by
  exact Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_double_one_impossible i h g f ir hr gr fr hi hir hhr hgr hfr hIr hIH hHG hGr hGF hFr

example
    (i h g ir hr : Nat)
    (hi : i≤12) (hir : ir<2) (hhr : hr<2)
    (hIr : carry i ir=1) (hHr : carry h hr=1)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr) :
    i=9 ∧ ir=1 ∧ h=9 ∧ hr=1 ∧ g=0 := by
  exact Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_high_middle_zero i h g ir hr hi hir hhr hIr hHr hIH hHG

example
    (i h g ir hr gr : Nat)
    (hir : ir<2) (hhr : hr<2)
    (hIr : carry i ir=0) (hHr : carry h hr=1) (hGr : carry g gr=0)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr) : 4≤i ∧ i≤7 := by
  exact Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_zero_port_range i h g ir hr gr hir hhr hIr hHr hGr hIH hHG

example
    (c p a e f i h g fr er ar pr : Nat)
    (hi : i<2) (hh : h<2) (hg : g<2)
    (hfr : fr<2) (her : er<2) (har : ar<2) (hpr : pr<2)
    (hf : f≤15) (he : e≤12) (ha : a≤15) (hp : p≤9)
    (hform : f=8+4*i+2*h+g)
    (hc : c=9 ∨ c=12)
    (hFr : carry f fr=1)
    (hFE : e=lowDigit f 1+lowDigit f fr)
    (hEA : a=lowDigit e 1+lowDigit 16 (carry e er))
    (hAP : p=lowDigit a 1+lowDigit 10 (carry a ar))
    (hPC : c=lowDigit p 0+lowDigit 2 (carry p pr)) :
    EightTerminalSourceCases c p a e f i h g fr er pr := by
  exact Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_terminal_source_cases c p a e f i h g fr er ar pr hi hh hg hfr her har hpr hf he ha hp hform hc hFr hFE hEA hAP hPC

example
    (c p a e f ib hb gb fb eb pb i h g F ir hr gr fr : Nat)
    (old : EightTerminalSourceCases c p a e f ib hb gb fb eb pb)
    (hi : i≤12) (hir : ir<2) (hhr : hr<2) (hgr : gr<2) (hfr : fr<2)
    (hIr : carry i ir=ib) (hHr : carry h hr=hb)
    (hGr : carry g gr=gb) (hFr : carry F fr=fb)
    (hIH : h=lowDigit i 0+lowDigit i ir)
    (hHG : g=lowDigit h 1+lowDigit h hr)
    (hGF : F=lowDigit g 1+lowDigit g gr) :
    EightFollowingCases c p a e f ib hb gb fb eb pb i h g ir hr := by
  exact Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_select c p a e f ib hb gb fb eb pb i h g F ir hr gr fr old hi hir hhr hgr hfr hIr hHr hGr hFr hIH hHG hGF

example
    (f e a p c g fr er ar pr cr : Nat)
    (hg : g<2) (hfr : fr<2) (her : er<2)
    (har : ar<2) (hpr : pr<2) (hcr : cr<2)
    (hF : f=1+g)
    (hFE : e=lowDigit f 1+lowDigit f fr)
    (hEA : a=lowDigit e 1+lowDigit 9 (carry e er))
    (hAP : p=lowDigit a 0+lowDigit 6 (carry a ar))
    (hPC : c=lowDigit p 0+lowDigit 7 (carry p pr))
    (hCr : carry c cr=1) :
    1≤f ∧ f≤2 ∧ 3≤e ∧ e≤6 ∧ e=2*f+1+fr ∧
      a=e+10 ∧ p=e+7 ∧ c=e+5 ∧ 9≤c ∧ c≤11 := by
  exact Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_nine_following_values f e a p c g fr er ar pr cr hg hfr her har hpr hcr hF hFE hEA hAP hPC hCr

#print axioms Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_incoming_shape
#check @Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_incoming_shape
#print axioms Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_upper
#check @Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_upper
#print axioms Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_double_one_impossible
#check @Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_double_one_impossible
#print axioms Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_high_middle_zero
#check @Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_high_middle_zero
#print axioms Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_zero_port_range
#check @Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_zero_port_range
#print axioms Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_terminal_source_cases
#check @Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_terminal_source_cases
#print axioms Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_select
#check @Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_select
#print axioms Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_nine_following_values
#check @Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_nine_following_values

#check @Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_incoming_shape
#check @Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_upper
#check @Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_double_one_impossible
#check @Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_high_middle_zero
#check @Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_zero_port_range
#check @Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_terminal_source_cases
#check @Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_following_select
#check @Actual196FirstGrowingFifteenEThreeEightFollowingScalar.e_three_eight_nine_following_values
