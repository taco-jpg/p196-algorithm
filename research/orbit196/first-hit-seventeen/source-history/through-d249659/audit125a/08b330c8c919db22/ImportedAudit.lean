import P196.Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar
open SevenColumn
open Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar.five_upper_reverse_eleventh_cases
example : ∀ (j i h jr jn ir hn : Nat)
    (_hjlo : 2≤j)
    (_hjhi : j≤13)
    (_hjn : jn<2)
    (_hir : ir<2)
    (_hJr : carry j jn=jr)
    (_hJI : i=lowDigit j 0+lowDigit 8 jr)
    (_hIr : carry i ir=1)
    (_hIH : h=lowDigit i 0+lowDigit i ir)
    (_hHr : carry h hn=0),
    9≤i ∧ i≤14 ∧ h≤9 ∧
    ((2≤j ∧ j≤6 ∧ jr=0 ∧ i=j+8) ∨
     (10≤j ∧ j≤13 ∧ jr=1 ∧ i=j-1)) := by
  intro j i h jr jn ir hn hjlo hjhi hjn hir hJr hJI hIr hIH hHr
  exact Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar.five_upper_reverse_eleventh_cases
    j i h jr jn ir hn hjlo hjhi hjn hir hJr hJI hIr hIH hHr
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar.five_upper_reverse_eleventh_cases

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar.three_delay_low_edge_ports
example : ∀ (q p z r : Nat)
    (_hq : q<19)
    (_hp : p<2)
    (_hz : z<2)
    (_hemit : 2=lowDigit q p+lowDigit (3+9*p) z)
    (_hreverse : carry q r=z),
    p=1 ∧ q=9 ∧ z=0 ∧ r=0 := by
  intro q p z r hq hp hz hemit hreverse
  exact Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar.three_delay_low_edge_ports
    q p z r hq hp hz hemit hreverse
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar.three_delay_low_edge_ports

#check @Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar.three_delay_high_edge_ports
example : ∀ (q p z r : Nat)
    (_hq : q<19)
    (_hp : p<2)
    (_hz : z<2)
    (_hr : r<2)
    (_hemit : 13=lowDigit q p+lowDigit (3+9*p) z)
    (_hreverse : carry q r=z),
    p=0 ∧ q=9 ∧ z=1 ∧ r=1 := by
  intro q p z r hq hp hz hr hemit hreverse
  exact Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar.three_delay_high_edge_ports
    q p z r hq hp hz hr hemit hreverse
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar.three_delay_high_edge_ports


#check @Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar.five_upper_reverse_eleventh_cases
#check @Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar.three_delay_low_edge_ports
#check @Actual196FirstGrowingFifteenEThreeTwelveFiveEleventhScalar.three_delay_high_edge_ports
