import P196.Actual196FirstGrowingFifteenEThreeTwelveFourExclusionScalar

open SevenColumn
open Actual196FirstGrowingFifteenEThreeTwelveFourExclusionScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (j i jr jrNext ir irNext h hrNext : Nat)
    (hjr : jr<2) (hjrNext : jrNext<2)
    (hir : ir<2) (hirNext : irNext<2) (hhrNext : hrNext<2)
    (hj : j≤14)
    (hJprevious : SevenColumn.carry 9 jr=1)
    (hJreverse : SevenColumn.carry j jrNext=jr)
    (hI : i=lowDigit j 1+lowDigit 9 jr)
    (hIreverse : SevenColumn.carry i irNext=ir)
    (hH : h=lowDigit 4 0+lowDigit 4 ir)
    (hHreverse : SevenColumn.carry h hrNext=1) : False :=
  @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionScalar.twelve_four_tenth_impossible j i jr jrNext ir irNext h hrNext hjr hjrNext hir hirNext hhrNext hj hJprevious hJreverse hI hIreverse hH hHreverse

#check @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionScalar.twelve_four_tenth_impossible
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFourExclusionScalar.twelve_four_tenth_impossible

#check @Actual196FirstGrowingFifteenEThreeTwelveFourExclusionScalar.twelve_four_tenth_impossible
