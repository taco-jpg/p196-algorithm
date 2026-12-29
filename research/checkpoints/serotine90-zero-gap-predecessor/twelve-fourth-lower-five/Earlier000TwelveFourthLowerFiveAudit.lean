import P196.Direct196Nongrowth.Earlier000TwelveFourthLowerFive
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000AncestorFourthPhysical
open P196.Direct196Nongrowth.Earlier000TwelveFourthLowerFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example
    (a d z : Nat) (hz : z ≤ 1)
    (hBack : 0 = (a + z) / 10)
    (hEmit : d + 10 * ((a + 1) / 10) = 2 * a + 1 + z) :
    1 ≤ d ∧ d ≤ 18 := by
  exact zero_back_low_one_output a d z hz hBack hEmit

#print axioms zero_back_low_one_output

example
    (q : Nat → Nat) (K : Nat) (hq : Admissible K q)
    (hK : 5 ≤ K) (hGrow : carry q K = 1)
    (hThird : q 3 = 4) (hPositive : 1 ≤ q 4) :
    5 ≤ nextColumns q K 4 := by
  exact growing_fourth_lower_five q K hq hK hGrow hThird hPositive

#print axioms growing_fourth_lower_five

example
    (s q u : Nat → Nat) (J K L : Nat)
    (hs : Admissible J s) (hq : Admissible K q)
    (hHistory : AncestorHistory s q u J K L)
    (hAncestor : AncestorFourthResult s q u J K)
    (hTwelve : s 3 = 12) :
    AncestorHistory s q u J K L ∧
    AncestorFourthResult s q u J K ∧
    1 ≤ q 4 ∧ 5 ≤ u 4 := by
  exact physical_twelve_fourth_lower_five s q u J K L hs hq hHistory hAncestor hTwelve

#print axioms physical_twelve_fourth_lower_five
