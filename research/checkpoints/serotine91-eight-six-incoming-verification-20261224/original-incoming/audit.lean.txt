import P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hULow : carry u i=0) (hUBack : carry u (L-i)=1)
    (hTLow : carry (nextColumns u L) i=0)
    (hTBack : carry (nextColumns u L) (L-i)=1)
    (hRLow : carry (nextColumns (nextColumns u L) L) i=1)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i)=1) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    carry u (L-(i+1))≤1 ∧ carry T (L-(i+1))≤1 ∧ carry R (L-(i+1))≤1 ∧
    (
  ((u i)=9 ∧ (T i)=9 ∧ (R i)=9 ∧ (Q i)=0 ∧ (carry u (L-(i+1)))=1 ∧ (carry T (L-(i+1)))=1 ∧ (carry R (L-(i+1)))=1) ∨
  ((u i)=14 ∧ (T i)=9 ∧ (R i)=9 ∧ (Q i)=0 ∧ (carry u (L-(i+1)))=1 ∧ (carry T (L-(i+1)))=1 ∧ (carry R (L-(i+1)))=1) ∨
  ((u i)=17 ∧ (T i)=14 ∧ (R i)=9 ∧ (Q i)=0 ∧ (carry u (L-(i+1)))=0 ∧ (carry T (L-(i+1)))=1 ∧ (carry R (L-(i+1)))=1) ∨
  ((u i)=17 ∧ (T i)=15 ∧ (R i)=10+(carry T (L-(i+1))) ∧ (Q i)=1+2*(carry T (L-(i+1)))+(carry R (L-(i+1))) ∧ (carry u (L-(i+1)))=1) ∨
  ((u i)=18 ∧ (T i)=16+(carry u (L-(i+1))) ∧ (R i)=12+2*(carry u (L-(i+1)))+(carry T (L-(i+1))) ∧ (Q i)=5+4*(carry u (L-(i+1)))+2*(carry T (L-(i+1)))+(carry R (L-(i+1))))) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming.actual_reflected_one_zero_following_rows u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack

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
    (hAPrevious : a m=3+9*carry a (A-m))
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
  ((u k)=18 ∧ (T k)=16+(carry u (L-(k+1))) ∧ (R k)=12+2*(carry u (L-(k+1)))+(carry T (L-(k+1))) ∧ (Q k)=5+4*(carry u (L-(k+1)))+2*(carry T (L-(k+1)))+(carry R (L-(k+1)))))) ∧
    2≤e k ∧ e k≤13 ∧
    carry a (k+1)=carry a (A-k) ∧ carry a (A-k)≤1 ∧
    ((u k=9 ∧ e k=10 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1 ∧
        a k=7+9*carry a (A-k)) ∨
     (u k=14 ∧ e k=6 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0 ∧
        a k=3+9*carry a (A-k)) ∨
     (u k=17 ∧ e k=9 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0 ∧
        carry e (E-(k+1))=0 ∧ a k=6+9*carry a (A-k)) ∨
     (u k=18 ∧ e k=9 ∧ carry e (E-k)=1 ∧ carry e (k+1)=0 ∧
        carry e (E-(k+1))=1 ∧ a k=6+9*carry a (A-k))) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming.physical_eight_incoming_following a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEPrevious hEPreviousBack hELow hAPrevious hALow hUL hUB hTL hTB hRL hRB

#print axioms P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming.actual_reflected_one_zero_following_rows
#print axioms P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming.physical_eight_incoming_following
