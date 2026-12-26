import P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance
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
    (hULow : carry u i=0) (hUBack : carry u (L-i)=0)
    (hTLow : carry (nextColumns u L) i=1)
    (hTBack : carry (nextColumns u L) (L-i)=0)
    (hRLow : carry (nextColumns (nextColumns u L) L) i=1)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hLower : 2≤u i) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    R i=9 ∧ Q i=9 ∧
    carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0 ∧
    carry u (i+1)=0 ∧ carry R (i+1)=1 ∧
    ((u i=2 ∧ T i=4 ∧ carry u (L-(i+1))=0 ∧ carry T (i+1)=0) ∨
     (u i=4 ∧ T i=9 ∧ carry u (L-(i+1))=1 ∧ carry T (i+1)=1)) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance.physical_low_zero_one_one_lower_two u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack hLower

example
    (a e u : Nat → Nat) (A E L p : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ b, b<E → nextColumns a A b=e b)
    (heu : ∀ b, b<L → nextColumns e E b=u b)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : p+3<A)
    (hEP : e p=5) (hEBP : carry e (E-p)=0)
    (hELQ : carry e (p+1)=0)
    (hAP : a p=2+9*carry a (A-p))
    (hALQ : carry a (p+1)=carry a (A-p))
    (hUL : carry u (p+1)=1) (hUB : carry u (L-(p+1))=0)
    (hTL : carry (nextColumns u L) (p+1)=0)
    (hTB : carry (nextColumns u L) (L-(p+1))=1)
    (hRL : carry (nextColumns (nextColumns u L) L) (p+1)=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(p+1))=1)
    (hQQ : nextColumns (nextColumns (nextColumns u L) L) L (p+1)=9) :
    let q := p+1
    let r := q+1
    let s := r+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let alpha := carry a (A-p)
    let beta := carry a (A-q)
    let gamma := carry a (A-r)
    let delta := carry a (A-s)
    u q=8 ∧ T q=17 ∧ R q=14 ∧ Q q=9 ∧
    carry u (L-r)=0 ∧ carry T (L-r)=0 ∧ carry R (L-r)=0 ∧
    carry u r=0 ∧ carry T r=1 ∧ carry R r=1 ∧
    u r=4 ∧ T r=9 ∧ R r=9 ∧ Q r=9 ∧
    carry u (L-s)=1 ∧ carry T (L-s)=0 ∧ carry R (L-s)=0 ∧
    carry u s=0 ∧ carry T s=1 ∧ carry R s=1 ∧
    alpha≤1 ∧ beta≤1 ∧ gamma≤1 ∧ delta≤1 ∧
    (a p=2 ∨ a p=11) ∧ carry e q=0 ∧ carry a q=alpha ∧
    ((e q=3 ∧ carry e (E-q)=0 ∧ carry e r=0 ∧
        a q=1+9*beta ∧ carry a r=beta ∧ (a q=1 ∨ a q=10) ∧
        ((e r=1 ∧ carry e (E-r)=0 ∧ carry e s=0 ∧
            ((a r=0 ∧ gamma=0 ∧ carry a s=0) ∨
             (a r=9 ∧ gamma=1 ∧ delta=1 ∧ carry a s=1 ∧ beta=1 ∧ a q=10))) ∨
         (e r=10 ∧ carry e (E-r)=1 ∧ carry e s=1 ∧
            ((a r=9 ∧ gamma=0 ∧ delta=0 ∧ carry a s=0 ∧ beta=0 ∧ a q=1) ∨
             (a r=18 ∧ gamma=1 ∧ carry a s=1))))) ∨
     (e q=12 ∧ carry e (E-q)=1 ∧ carry e r=1 ∧
        a q=9 ∧ beta=1 ∧ carry a r=0 ∧ gamma=1 ∧ alpha=0 ∧ a p=2 ∧
        e r=1 ∧ carry e (E-r)=0 ∧ carry e s=0 ∧
        a r=11 ∧ carry a s=1)) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance.physical_mirrored_thirteen_advance a e u A E L p ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEP hEBP hELQ hAP hALQ hUL hUB hTL hTB hRL hRB hQQ

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance.physical_low_zero_one_one_lower_two
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance.physical_mirrored_thirteen_advance
