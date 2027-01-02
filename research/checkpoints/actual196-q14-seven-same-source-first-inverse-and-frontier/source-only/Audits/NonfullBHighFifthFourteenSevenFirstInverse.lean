import P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenFirstInverse
namespace NonfullBHighFifthFourteenSevenFirstInverseAudit
open SevenColumn SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false

example
    (a b c : Nat)
    (ha : a=8 ∨ a=17)
    (hb : b=1 ∨ b=10)
    (hc : c=6 ∨ c=7 ∨ c=15 ∨ c=16) :
    fastLongPred 10 [10,12,18,11,17,17,14,a,b,c] =
      [[5,6,9,5,18,18,6,(if a=8 then 14 else 18),
        (if a=8 then 0 else 10)+(if b=1 then 0 else 4),
        (if b=1 then 0 else 10)+(c-(if a=8 then 0 else 1))/2]] :=
  P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenFirstInverse.original_ten_column_singleton a b c ha hb hc

#check P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenFirstInverse.original_ten_column_singleton
#print axioms P196.Actual196NongrowthAdjacency.NonfullBHighFifthFourteenSevenFirstInverse.original_ten_column_singleton
end NonfullBHighFifthFourteenSevenFirstInverseAudit
