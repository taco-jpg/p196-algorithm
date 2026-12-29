import P196.Direct196Nongrowth.Earlier000GrowingSeventeenHighSixthObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000GrowingSeventeenHighSixthObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example (b s : Nat → Nat) (B S : Nat)
    (hb : Admissible B b) (hs : Admissible S s)
    (hB : 7 ≤ B) (hS : 7 ≤ S)
    (hGrow : carry b B = 1)
    (hMap : nextColumns b B 6 = s 6)
    (hb5 : b 5 = 17) (hb6 : 13 ≤ b 6)
    (hBackS : carry s (S-6) = 0) : False := by
  exact physical_growing_seventeen_high_sixth_impossible
    b s B S hb hs hB hS hGrow hMap hb5 hb6 hBackS

#print axioms physical_growing_seventeen_high_sixth_impossible
