import P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (e u : Nat → Nat) (E L k : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hRoom : k+2<E)
    (hEPrevious : e k=8+9*carry e (E-k))
    (hELow : carry e (k+1)=carry e (E-k))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u (k+1)=0) (hUB : carry u (L-(k+1))=1)
    (hTL : carry (nextColumns u L) (k+1)=1)
    (hTB : carry (nextColumns u L) (L-(k+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (k+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(k+1))=1)
    (hUNine : u (k+1)=9) :
    let p := k+1
    let q := p+1
    (    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u p=9 ∧ T p=9 ∧ R p=9 ∧ Q p=9 ∧
    carry u (L-(p+1))=1 ∧ carry T (L-(p+1))=0 ∧ carry R (L-(p+1))=1 ∧
    carry u (p+1)=0 ∧ carry T (p+1)=1 ∧ carry R (p+1)=0) ∧
    (    carry e (E-k)≤1 ∧ carry e (E-p)≤1 ∧
    carry e (E-(p+1))≤1 ∧ carry e (p+1)≤1 ∧
    e p+carry e (E-p)=1+10*carry e (p+1) ∧
    e p=1+9*carry e (E-p) ∧ carry e (p+1)=carry e (E-p) ∧
    ((e p=1 ∧ carry e (E-p)=0 ∧ carry e (p+1)=0) ∨
      (e p=10 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1))) ∧
    (    (    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u q=9 ∧ T q=9 ∧ R q=9 ∧ Q q=9 ∧
    carry u (L-(q+1))=1 ∧ carry T (L-(q+1))=0 ∧ carry R (L-(q+1))=1 ∧
    carry u (q+1)=0 ∧ carry T (q+1)=1 ∧ carry R (q+1)=0) ∧
    carry e (E-(q-1))≤1 ∧ carry e (E-q)≤1 ∧
    carry e (E-(q+1))≤1 ∧ carry e (q+1)≤1 ∧
    u q+carry e (E-(q-1))=output e q+1+carry e (E-q) ∧
    e q+carry e (E-q)=8+10*carry e (q+1) ∧
    e q=8+9*carry e (E-q) ∧ carry e (q+1)=carry e (E-q) ∧
    ((e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0) ∨
      (e q=17 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1))) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn.physical_eight_seventeen_nine_pair e u E L k he hu hLE heg heu hRoom hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine

example
    (a e u : Nat → Nat) (A E L k base : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hEA : E=A+1) (hLE : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ j, j<E → nextColumns a A j=e j)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hRoom : k+2<A) (hBase : base=5 ∨ base=7)
    (hAPrevious : a k=base+9*carry a (A-k))
    (hALow : carry a (k+1)=carry a (A-k))
    (hEPrevious : e k=8+9*carry e (E-k))
    (hELow : carry e (k+1)=carry e (E-k))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u (k+1)=0) (hUB : carry u (L-(k+1))=1)
    (hTL : carry (nextColumns u L) (k+1)=1)
    (hTB : carry (nextColumns u L) (L-(k+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (k+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(k+1))=1)
    (hUNine : u (k+1)=9) :
    (    let p := k+1
    let q := p+1
    (    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u p=9 ∧ T p=9 ∧ R p=9 ∧ Q p=9 ∧
    carry u (L-(p+1))=1 ∧ carry T (L-(p+1))=0 ∧ carry R (L-(p+1))=1 ∧
    carry u (p+1)=0 ∧ carry T (p+1)=1 ∧ carry R (p+1)=0) ∧
    (    carry e (E-k)≤1 ∧ carry e (E-p)≤1 ∧
    carry e (E-(p+1))≤1 ∧ carry e (p+1)≤1 ∧
    e p+carry e (E-p)=1+10*carry e (p+1) ∧
    e p=1+9*carry e (E-p) ∧ carry e (p+1)=carry e (E-p) ∧
    ((e p=1 ∧ carry e (E-p)=0 ∧ carry e (p+1)=0) ∨
      (e p=10 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1))) ∧
    (    (    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u q=9 ∧ T q=9 ∧ R q=9 ∧ Q q=9 ∧
    carry u (L-(q+1))=1 ∧ carry T (L-(q+1))=0 ∧ carry R (L-(q+1))=1 ∧
    carry u (q+1)=0 ∧ carry T (q+1)=1 ∧ carry R (q+1)=0) ∧
    carry e (E-(q-1))≤1 ∧ carry e (E-q)≤1 ∧
    carry e (E-(q+1))≤1 ∧ carry e (q+1)≤1 ∧
    u q+carry e (E-(q-1))=output e q+1+carry e (E-q) ∧
    e q+carry e (E-q)=8+10*carry e (q+1) ∧
    e q=8+9*carry e (E-q) ∧ carry e (q+1)=carry e (E-q) ∧
    ((e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0) ∨
      (e q=17 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1)))) ∧
    (    let p := k+1
    let q := p+1
    carry a (A-k)≤1 ∧ carry a (A-p)≤1 ∧ carry a (A-q)≤1 ∧
    carry a (A-(q+1))≤1 ∧
    a p+carry a p+a k+carry a (A-p)=
      e p+10*carry a (A-k)+10*carry a q ∧
    a q+carry a q+a p+carry a (A-q)=
      e q+10*carry a (A-p)+10*carry a (q+1) ∧
    e p=10 ∧ carry e (E-p)=1 ∧ carry e q=1 ∧
    a p=(10-base)+9*carry a (A-p) ∧ carry a q=carry a (A-p) ∧
    e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0 ∧
    a q=(base-2)+9*carry a (A-q) ∧ carry a (q+1)=carry a (A-q)) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn.physical_seven_five_nine_pair a e u A E L k base ha he hu hEA hLE hag heg hae heu hRoom hBase hAPrevious hALow hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn.physical_eight_seventeen_nine_pair
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn.physical_seven_five_nine_pair
