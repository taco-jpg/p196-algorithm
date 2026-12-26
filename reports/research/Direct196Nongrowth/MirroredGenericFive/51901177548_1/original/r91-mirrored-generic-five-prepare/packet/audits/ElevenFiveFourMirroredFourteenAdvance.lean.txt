import P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance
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
    (hULow : carry u i=1) (hUBack : carry u (L-i)=0)
    (hTLow : carry (nextColumns u L) i=1)
    (hTBack : carry (nextColumns u L) (L-i)=0)
    (hRLow : carry (nextColumns (nextColumns u L) L) i=0)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hLower : 8≤u i) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
    carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=1 ∧
    carry u (i+1)=1 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0 := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance.physical_low_one_one_zero_lower_eight u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack hLower

example
    (a e u : Nat → Nat) (A E L p : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ s, s<E → nextColumns a A s=e s)
    (heu : ∀ s, s<L → nextColumns e E s=u s)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : p+2<A)
    (hEP : e p=6) (hEBP : carry e (E-p)=0)
    (hELQ : carry e (p+1)=0)
    (hAP : a p=3+9*carry a (A-p))
    (hALQ : carry a (p+1)=carry a (A-p))
    (hUL : carry u (p+1)=1) (hUB : carry u (L-(p+1))=1)
    (hTL : carry (nextColumns u L) (p+1)=1)
    (hTB : carry (nextColumns u L) (L-(p+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (p+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(p+1))=1)
    (hUQ : u (p+1)=14) :
    let q := p+1
    let r := q+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let alpha := carry a (A-p)
    let beta := carry a (A-q)
    let gamma := carry a (A-r)
    u q=14 ∧ T q=9 ∧ R q=9 ∧ Q q=9 ∧
    carry u (L-r)=0 ∧ carry T (L-r)=0 ∧ carry R (L-r)=1 ∧
    carry u r=1 ∧ carry T r=1 ∧ carry R r=0 ∧
    e q=8 ∧ carry e (E-q)=0 ∧ carry e r=0 ∧
    a q=5+9*beta ∧ carry a r=beta ∧ alpha≤1 ∧ beta≤1 ∧
    (a p=3 ∨ a p=12) ∧ (a q=5 ∨ a q=14) ∧
    u r=9 ∧ T r=9 ∧ R r=9 ∧ Q r=9 ∧
    carry u (L-(r+1))=0 ∧ carry T (L-(r+1))=0 ∧ carry R (L-(r+1))=1 ∧
    carry u (r+1)=1 ∧ carry T (r+1)=1 ∧ carry R (r+1)=0 ∧
    e r=10 ∧ carry e (E-r)=1 ∧ carry e (r+1)=1 ∧
    a r=5+9*gamma ∧ carry a (r+1)=gamma ∧ gamma≤1 ∧
    (a r=5 ∨ a r=14) ∧ carry u (L-q)=1 ∧
    carry e q=0 ∧ carry a q=alpha := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance.physical_mirrored_fourteen_advance a e u A E L p ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEP hEBP hELQ hAP hALQ hUL hUB hTL hTB hRL hRB hUQ

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance.physical_low_one_one_zero_lower_eight
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance.physical_mirrored_fourteen_advance
