import P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveExclusion
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (e u : Nat → Nat) (E L p t : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : p+2<E)
    (hEP : e p=6) (hEBack : carry e (E-p)=0)
    (hELow : carry e (p+1)=0)
    (hULow : carry u (p+1)=1)
    (hTLow : carry (nextColumns u L) (p+1)=1)
    (hRLow : carry (nextColumns (nextColumns u L) L) (p+1)=0)
    (hBefore : p<t)
    (hExit :
      nextColumns (nextColumns (nextColumns u L) L) L t=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L t=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L t=14)
    (hRun : ∀ j, p+1≤j → j<t →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    u (p+1)≠12 := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveExclusion.physical_six_incoming_twelve_exit_impossible e u E L p t he hu hEL heg heu hU0 hT0 hR0 hRoom hEP hEBack hELow hULow hTLow hRLow hBefore hExit hRun

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveExclusion.physical_six_incoming_twelve_exit_impossible
