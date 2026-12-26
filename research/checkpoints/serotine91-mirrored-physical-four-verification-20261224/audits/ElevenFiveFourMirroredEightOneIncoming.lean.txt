import P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourMirroredNext
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (u : Nat → Nat) (L p : Nat) (hu : Admissible L u) (hp : p<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u p=0) (hUB : carry u (L-p)=1)
    (hTL : carry (nextColumns u L) p=1)
    (hTB : carry (nextColumns u L) (L-p)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) p=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-p)=1)
    (hQ9 : nextColumns (nextColumns (nextColumns u L) L) L p=9) :
    (let T := nextColumns u L
  let R := nextColumns T L
  let eta := carry u (L-(p+1))
  let theta := carry T (L-(p+1))
  let phi := carry R (L-(p+1))
  (u p=9 ∧ T p=9 ∧ R p=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧
    carry u (p+1)=0 ∧ carry T (p+1)=1 ∧ carry R (p+1)=0) ∨
  (u p=12 ∧ T p=4 ∧ R p=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧
    carry u (p+1)=1 ∧ carry T (p+1)=0 ∧ carry R (p+1)=0) ∨
  (u p=13 ∧ T p=6 ∧ R p=14 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧
    carry u (p+1)=1 ∧ carry T (p+1)=0 ∧ carry R (p+1)=1) ∨
  (u p=14 ∧ T p=9 ∧ R p=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧
    carry u (p+1)=1 ∧ carry T (p+1)=1 ∧ carry R (p+1)=0)) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming.actual_reflected_mirrored_nine_rows u L p hu hp hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQ9

example
    (a e u : Nat → Nat) (A E L v : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hEA : E=A+1) (hLE : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ j, j<E → nextColumns a A j=e j)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hRoom : v+1<A)
    (hEPrevious : e v=8) (hEBackPrevious : carry e (E-v)=0)
    (hELow : carry e (v+1)=0)
    (hAPrevious : a v=1+9*carry a (A-v))
    (hALow : carry a (v+1)=carry a (A-v))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u (v+1)=0) (hUB : carry u (L-(v+1))=1)
    (hTL : carry (nextColumns u L) (v+1)=1)
    (hTB : carry (nextColumns u L) (L-(v+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (v+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(v+1))=1)
    (hQ9 : nextColumns (nextColumns (nextColumns u L) L) L (v+1)=9) :
    let w := v+1
    let alpha := carry a (A-v)
    let beta := carry a (A-w)
    let delta := carry a (A-(w+1))
    let epsilon := carry e (E-w)
    (let T := nextColumns u L
  let R := nextColumns T L
  let eta := carry u (L-(w+1))
  let theta := carry T (L-(w+1))
  let phi := carry R (L-(w+1))
  (u w=9 ∧ T w=9 ∧ R w=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧
    carry u (w+1)=0 ∧ carry T (w+1)=1 ∧ carry R (w+1)=0) ∨
  (u w=12 ∧ T w=4 ∧ R w=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧
    carry u (w+1)=1 ∧ carry T (w+1)=0 ∧ carry R (w+1)=0) ∨
  (u w=13 ∧ T w=6 ∧ R w=14 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧
    carry u (w+1)=1 ∧ carry T (w+1)=0 ∧ carry R (w+1)=1) ∨
  (u w=14 ∧ T w=9 ∧ R w=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧
    carry u (w+1)=1 ∧ carry T (w+1)=1 ∧ carry R (w+1)=0)) ∧
    alpha≤1 ∧ beta≤1 ∧ delta≤1 ∧ carry a (w+1)≤1 ∧
    epsilon≤1 ∧ carry e (E-(w+1))≤1 ∧
    (a v=1 ∨ a v=10) ∧ e w≤11 ∧
    e w+alpha=output a w+1+beta ∧
    a w+beta+1=e w+10*carry a (w+1) ∧
    u w=e w%10+8+epsilon ∧ carry e (w+1)=e w/10 ∧
    ((u w=9 ∧ e w=1 ∧ epsilon=0 ∧ carry e (w+1)=0 ∧
        a w=0 ∧ beta=0 ∧ carry a (w+1)=0) ∨
     (u w=9 ∧ e w=1 ∧ epsilon=0 ∧ carry e (w+1)=0 ∧
        a w=9 ∧ beta=1 ∧ carry a (w+1)=1 ∧
        alpha=1 ∧ delta=1 ∧ a v=10) ∨
     (u w=9 ∧ e w=10 ∧ epsilon=1 ∧ carry e (w+1)=1 ∧
        a w=9 ∧ beta=0 ∧ carry a (w+1)=0 ∧
        alpha=0 ∧ delta=0 ∧ a v=1) ∨
     (u w=9 ∧ e w=10 ∧ epsilon=1 ∧ carry e (w+1)=1 ∧
        a w=18 ∧ beta=1 ∧ carry a (w+1)=1) ∨
     (u w=12 ∧ e w=4 ∧ epsilon=0 ∧ carry e (w+1)=0 ∧
        a w=3+9*beta ∧ carry a (w+1)=beta) ∨
     (u w=13 ∧ e w=5 ∧ epsilon=0 ∧ carry e (w+1)=0 ∧
        a w=4+9*beta ∧ carry a (w+1)=beta) ∨
     (u w=14 ∧ e w=6 ∧ epsilon=0 ∧ carry e (w+1)=0 ∧
        a w=5+9*beta ∧ carry a (w+1)=beta)) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming.physical_eight_one_incoming_rows a e u A E L v ha he hu hEA hLE hag heg hae heu hRoom hEPrevious hEBackPrevious hELow hAPrevious hALow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQ9

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming.actual_reflected_mirrored_nine_rows
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming.physical_eight_one_incoming_rows
