import P196.Direct196Nongrowth.ElevenFiveFourEightSixIncoming
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

#print axioms P196.Direct196Nongrowth.ElevenFiveFourEightSixIncoming.physical_eight_six_incoming_following

example
    (a e u : Nat → Nat) (A E L m : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ p, p<E → nextColumns a A p=e p)
    (heu : ∀ p, p<L → nextColumns e E p=u p)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : m+1<A)
    (hEPrevious : e m=8) (hEPreviousBack : carry e (E-m)=0)
    (hELow : carry e (m+1)=0)
    (hAPrevious : a m=6+9*carry a (A-m))
    (hALow : carry a (m+1)=carry a (A-m))
    (hUL : carry u (m+1)=0) (hUB : carry u (L-(m+1))=1)
    (hTL : carry (nextColumns u L) (m+1)=0)
    (hTB : carry (nextColumns u L) (L-(m+1))=1)
    (hRL : carry (nextColumns (nextColumns u L) L) (m+1)=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(m+1))=1) :
    let k := m+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (carry u (L-(k+1))≤1 ∧ carry T (L-(k+1))≤1 ∧ carry R (L-(k+1))≤1 ∧
      (
((u k)=9 ∧ (T k)=9 ∧ (R k)=9 ∧ (Q k)=0 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=1 ∧ (carry R (L-(k+1)))=1) ∨
  ((u k)=14 ∧ (T k)=9 ∧ (R k)=9 ∧ (Q k)=0 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=1 ∧ (carry R (L-(k+1)))=1) ∨
  ((u k)=17 ∧ (T k)=14 ∧ (R k)=9 ∧ (Q k)=0 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=1 ∧ (carry R (L-(k+1)))=1) ∨
  ((u k)=17 ∧ (T k)=15 ∧ (R k)=10+(carry T (L-(k+1))) ∧ (Q k)=1+2*(carry T (L-(k+1)))+(carry R (L-(k+1))) ∧ (carry u (L-(k+1)))=1) ∨
  ((u k)=18 ∧ (T k)=16+(carry u (L-(k+1))) ∧ (R k)=12+2*(carry u (L-(k+1)))+(carry T (L-(k+1))) ∧ (Q k)=5+4*(carry u (L-(k+1)))+2*(carry T (L-(k+1)))+(carry R (L-(k+1))))
      )) ∧
    5≤e k ∧ e k≤16 ∧
    carry a (k+1)=carry a (A-k) ∧ carry a (A-k)≤1 ∧
    ((u k=9 ∧ e k=10 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1 ∧
        a k=4+9*carry a (A-k)) ∨
     (u k=14 ∧ e k=6 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0 ∧
        a k=9*carry a (A-k) ∧
        (a k=9 → carry a (A-m)=1 ∧ carry a (A-(k+1))=1)) ∨
     (u k=14 ∧ e k=15 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1 ∧
        a k=9+9*carry a (A-k) ∧
        (a k=9 → carry a (A-m)=0 ∧ carry a (A-(k+1))=0)) ∨
     (u k=17 ∧ e k=9 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0 ∧
        carry e (E-(k+1))=0 ∧ a k=3+9*carry a (A-k)) ∨
     (u k=18 ∧ e k=9 ∧ carry e (E-k)=1 ∧ carry e (k+1)=0 ∧
        carry e (E-(k+1))=1 ∧ a k=3+9*carry a (A-k))) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourEightSixIncoming.physical_eight_six_incoming_following a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEPrevious hEPreviousBack hELow hAPrevious hALow hUL hUB hTL hTB hRL hRB
