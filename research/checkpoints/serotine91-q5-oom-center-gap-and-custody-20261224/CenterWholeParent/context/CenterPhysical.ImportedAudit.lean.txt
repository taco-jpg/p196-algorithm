import P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (a e u : Nat → Nat) (A E L k : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ m, m<L → nextColumns e E m=u m)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hBefore : k<A/2)
    (hAK : a k=5 ∨ a k=14)
    (hAP : a (k+1)=3+9*carry a (A-(k+1)))
    (hEP : e (k+1)=8)
    (hELow : carry e ((k+1)+1)=0)
    (hEBack : carry e (E-(k+1))=0)
    (hULow : carry u ((k+1)+1)=0)
    (hTLow : carry (nextColumns u L) ((k+1)+1)=0)
    (hRLow : carry (nextColumns (nextColumns u L) L) ((k+1)+1)=1)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-((k+1)+1))=1) :
    k+1<A/2 :=
  P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap.physical_repeat_zero_center_gap
    a e u A E L k ha he hu hAE hEL heg heu hU0 hT0 hBefore
    hAK hAP hEP hELow hEBack hULow hTLow hRLow hRBack

#print axioms P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap.physical_repeat_zero_center_gap
