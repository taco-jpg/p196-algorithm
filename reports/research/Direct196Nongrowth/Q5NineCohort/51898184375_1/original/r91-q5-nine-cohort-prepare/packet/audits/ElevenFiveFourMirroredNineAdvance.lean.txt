import P196.Direct196Nongrowth.ElevenFiveFourMirroredNineAdvance
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (a e u : Nat → Nat) (A E L p : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ q, q<E → nextColumns a A q=e q)
    (heu : ∀ q, q<L → nextColumns e E q=u q)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : p+1<A)
    (hEP : e p=10) (hEBP : carry e (E-p)=1)
    (hELQ : carry e (p+1)=1)
    (hAP : a p=7+9*carry a (A-p))
    (hALQ : carry a (p+1)=carry a (A-p))
    (hUL : carry u (p+1)=0) (hUB : carry u (L-(p+1))=1)
    (hTL : carry (nextColumns u L) (p+1)=1)
    (hTB : carry (nextColumns u L) (L-(p+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (p+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(p+1))=1) :
    let q := p+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let alpha := carry a (A-p)
    let beta := carry a (A-q)
    u q=9 ∧ T q=9 ∧ R q=9 ∧ Q q=9 ∧
    carry u (L-(q+1))=1 ∧ carry T (L-(q+1))=0 ∧ carry R (L-(q+1))=1 ∧
    carry u (q+1)=0 ∧ carry T (q+1)=1 ∧ carry R (q+1)=0 ∧
    carry e q=1 ∧ carry a q=alpha ∧ alpha≤1 ∧ beta≤1 ∧
    (a p=7 ∨ a p=16) ∧
    ((e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0 ∧
        a q=1+9*beta ∧ carry a (q+1)=beta) ∨
     (e q=17 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1 ∧
        a q=9 ∧ beta=1 ∧ carry a (A-(q+1))=1 ∧
        carry a (q+1)=0 ∧ alpha=0 ∧ a p=7)) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredNineAdvance.physical_mirrored_nine_advance a e u A E L p ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEP hEBP hELQ hAP hALQ hUL hUB hTL hTB hRL hRB

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredNineAdvance.physical_mirrored_nine_advance
