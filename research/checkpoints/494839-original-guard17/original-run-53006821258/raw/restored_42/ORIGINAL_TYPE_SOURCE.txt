import P196.OriginalArithmeticGuard.SmallOddEntryExclusion

noncomputable section
namespace P196.OriginalArithmeticGuard.SmallOddEntryExclusion

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.TwoStepRefinement
open P196.OriginalArithmeticGuard.OddNearFullFirstEdge
open P196.OriginalArithmeticGuard.OddTwoStepNormalForm
open P196.OriginalArithmeticGuard.CanonicalGrowingEntry
open P196.OriginalArithmeticGuard.GrowingCollarFiniteBad
set_option autoImplicit false
set_option Elab.async false

example {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (v w : Word)
    (old : OddEntryProvenance M v 3 w) :
    carry (columns w) (width w) = 0 :=
  provenance_three_pairs_flat M hc hs v w old

example {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (v w : Word)
    (old : OddEntryProvenance M v 5 w)
    (hhead : nextColumns (columns w) (width w) 0 = 9)
    (hcenter : nextColumns (columns w) (width w) 5 = 10) :
    carry (columns w) (width w) = 0 :=
  provenance_special_five_pairs_flat M hc hs v w old hhead hcenter

example {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (v : Word) (m : Nat) (w : Word)
    (old : OddEntryProvenance M v m w)
    (hm : 3 ≤ m) (hn : (m - 2) % 2 = 1)
    (hG : carry (columns w) (width w) = 1) : 5 ≤ m :=
  provenance_odd_growing_stock_lower M hc hs v m w old hm hn hG

example {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (v : Word) (m : Nat) (w : Word)
    (old : OddEntryProvenance M v m w)
    (hm : 3 ≤ m) (hn : (m - 2) % 2 = 1)
    (hG : carry (columns w) (width w) = 1)
    (hhead : nextColumns (columns w) (width w) 0 = 9)
    (hcenter : nextColumns (columns w) (width w) m = 10) : 7 ≤ m :=
  provenance_special_growing_stock_lower M hc hs v m w old hm hn hG hhead hcenter

end P196.OriginalArithmeticGuard.SmallOddEntryExclusion

#print axioms P196.OriginalArithmeticGuard.SmallOddEntryExclusion.provenance_three_pairs_flat
#print axioms P196.OriginalArithmeticGuard.SmallOddEntryExclusion.provenance_special_five_pairs_flat
#print axioms P196.OriginalArithmeticGuard.SmallOddEntryExclusion.provenance_odd_growing_stock_lower
#print axioms P196.OriginalArithmeticGuard.SmallOddEntryExclusion.provenance_special_growing_stock_lower

end
