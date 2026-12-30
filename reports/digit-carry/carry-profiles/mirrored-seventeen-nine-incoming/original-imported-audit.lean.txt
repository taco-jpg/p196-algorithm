import P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming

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
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : m+1<A)
    (hEPrevious : e m=17) (hEPreviousBack : carry e (E-m)=1)
    (hELow : carry e (m+1)=1)
    (hAPrevious : a m=9) (hAPreviousBack : carry a (A-m)=1)
    (hABack : carry a (A-(m+1))=1) (hALow : carry a (m+1)=0)
    (hUL : carry u (m+1)=0) (hUB : carry u (L-(m+1))=1)
    (hTL : carry (nextColumns u L) (m+1)=1)
    (hTB : carry (nextColumns u L) (L-(m+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (m+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(m+1))=1) :
    let k := m+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    e k≤8 ∧ u k=e k+8 ∧ a k=e k+10 ∧
    carry e (E-k)=0 ∧ carry e (k+1)=0 ∧
    carry a (A-k)=1 ∧ carry a (k+1)=1 ∧
    ((u k=9 ∧ e k=1 ∧ a k=11 ∧ carry u (k+1)=0) ∨
     (u k=12 ∧ e k=4 ∧ a k=14 ∧ carry u (k+1)=1) ∨
     (u k=13 ∧ e k=5 ∧ a k=15 ∧ carry u (k+1)=1) ∨
     (u k=14 ∧ e k=6 ∧ a k=16 ∧ carry u (k+1)=1)) ∧
    ((Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14) →
      (((u k)=9 ∧ (T k)=9 ∧ (R k)=9 ∧ (Q k)=9 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=1 ∧ (carry u (k+1))=0 ∧ (carry T (k+1))=1 ∧ (carry R (k+1))=0) ∨
    ((u k)=12 ∧ (T k)=4 ∧ (R k)=9 ∧ (Q k)=9 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=1 ∧ (carry u (k+1))=1 ∧ (carry T (k+1))=0 ∧ (carry R (k+1))=0) ∨
    ((u k)=13 ∧ (T k)=6 ∧ (R k)=14 ∧ (Q k)=9 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=1 ∧ (carry R (L-(k+1)))=1 ∧ (carry u (k+1))=1 ∧ (carry T (k+1))=0 ∧ (carry R (k+1))=1) ∨
    ((u k)=13 ∧ (T k)=7 ∧ (R k)=15 ∧ (Q k)=10 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=0 ∧ (carry u (k+1))=1 ∧ (carry T (k+1))=0 ∧ (carry R (k+1))=1) ∨
    ((u k)=13 ∧ (T k)=7 ∧ (R k)=15 ∧ (Q k)=11 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=1 ∧ (carry u (k+1))=1 ∧ (carry T (k+1))=0 ∧ (carry R (k+1))=1) ∨
    ((u k)=14 ∧ (T k)=8 ∧ (R k)=17 ∧ (Q k)=14 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=0 ∧ (carry u (k+1))=1 ∧ (carry T (k+1))=0 ∧ (carry R (k+1))=1) ∨
    ((u k)=14 ∧ (T k)=9 ∧ (R k)=9 ∧ (Q k)=9 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=1 ∧ (carry u (k+1))=1 ∧ (carry T (k+1))=1 ∧ (carry R (k+1))=0))) := by
  simpa only [P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming.MirroredSeventeenRows] using
    (P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming.physical_mirrored_seventeen_nine_incoming a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEPrevious hEPreviousBack hELow hAPrevious hAPreviousBack hABack hALow hUL hUB hTL hTB hRL hRB)

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming.physical_mirrored_seventeen_nine_incoming
