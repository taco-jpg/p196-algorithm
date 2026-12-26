import P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (a e : Nat → Nat) (A E m : Nat)
    (ha : Admissible A a) (he : Admissible E e)
    (hAE : E=A+1) (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ p, p<E → nextColumns a A p=e p)
    (hRoom : m+1<A)
    (hEPrevious : e m=10) (hEPreviousBack : carry e (E-m)=1)
    (hELow : carry e (m+1)=1)
    (hAPrevious : a m=7+9*carry a (A-m))
    (hALow : carry a (m+1)=carry a (A-m))
    (hUNine : nextColumns e E (m+1)=9) :
    let k := m+1
    6≤e k ∧ e k≤17 ∧
    ((e k=8 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0 ∧
        a k=1+9*carry a (A-k) ∧
        carry a (k+1)=carry a (A-k) ∧ carry a (A-k)≤1) ∨
     (e k=17 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1 ∧
        a k=9 ∧ carry a (A-k)=1 ∧ carry a (A-(k+1))=1 ∧
        carry a (k+1)=0 ∧ carry a (A-m)=0 ∧ carry a k=0 ∧ a m=7)) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming.physical_ten_seven_incoming a e A E m ha he hAE hag heg hae hRoom hEPrevious hEPreviousBack hELow hAPrevious hALow hUNine

#print axioms P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming.physical_ten_seven_incoming
