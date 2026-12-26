import P196.Direct196Nongrowth.ElevenFiveFourFiveIncomingCore
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (a e u : Nat → Nat) (A E L m : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ p, p<E → nextColumns a A p=e p)
    (heu : ∀ p, p<L → nextColumns e E p=u p)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hRoom : m+1<A)
    (hEPrevious : e m=10)
    (hEPreviousBack : carry e (E-m)=1)
    (hELow : carry e (m+1)=1)
    (hAPrevious : a m=5+9*carry a (A-m))
    (hALow : carry a (m+1)=carry a (A-m))
    (hUL : carry u (m+1)=0)
    (hUB : carry u (L-(m+1))=0)
    (hTL : carry (nextColumns u L) (m+1)=1)
    (hTB : carry (nextColumns u L) (L-(m+1))=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(m+1))=1) :
    let k := m+1
    (u k=2 ∨ u k=3 ∨ u k=4) ∧
    e k=u k+8 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1 ∧
    a k=u k+3+9*carry a (A-k) ∧ carry a (k+1)=carry a (A-k) ∧
    carry a (A-k)≤1 ∧ carry a k=carry a (A-m) ∧ carry e k=1 ∧
    (a m=5 ∨ a m=14) ∧ carry a (A-m)≤1 :=
  P196.Direct196Nongrowth.ElevenFiveFourFiveIncomingCore.physical_five_tail_incoming_profile a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hRoom hEPrevious hEPreviousBack hELow hAPrevious hALow hUL hUB hTL hTB hRB

#print axioms P196.Direct196Nongrowth.ElevenFiveFourFiveIncomingCore.physical_five_tail_incoming_profile
