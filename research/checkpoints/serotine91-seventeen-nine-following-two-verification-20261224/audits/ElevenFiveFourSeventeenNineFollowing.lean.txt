import P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineFollowing
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

#print axioms P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineFollowing.actual_low_one_zero_one_back_one_following
#print axioms P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineFollowing.physical_one_eleven_following
#print axioms P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineFollowing.physical_six_sixteen_following

example
    (u : Nat → Nat) (L k : Nat) (hu : Admissible L u) (hkL : k<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u k=1) (hUB : carry u (L-k)=1)
    (hTL : carry (nextColumns u L) k=0)
    (hTB : carry (nextColumns u L) (L-k)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) k=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-k)=1)
    (hUpper : u k≤16) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    R k=9 ∧ Q k=0 ∧
    carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧
    carry u (k+1)=1 ∧ carry R (k+1)=1 ∧
    ((u k=14 ∧ T k=9 ∧ carry u (L-(k+1))=0 ∧ carry T (k+1)=0) ∨
     (u k=16 ∧ T k=14 ∧ carry u (L-(k+1))=1 ∧ carry T (k+1)=1)) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineFollowing.actual_low_one_zero_one_back_one_following u L k hu hkL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUpper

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
    (hEPrevious : e m=1) (hEPreviousBack : carry e (E-m)=0)
    (hELow : carry e (m+1)=0)
    (hAPrevious : a m=11) (hAPreviousBack : carry a (A-m)=1)
    (hALow : carry a (m+1)=1)
    (hUL : carry u (m+1)=0) (hUB : carry u (L-(m+1))=1)
    (hTL : carry (nextColumns u L) (m+1)=0)
    (hTB : carry (nextColumns u L) (L-(m+1))=1)
    (hRL : carry (nextColumns (nextColumns u L) L) (m+1)=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(m+1))=1) :
    let k := m+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u k=9 ∧ T k=9 ∧ R k=9 ∧ Q k=0 ∧
    carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧
    carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1 ∧
    e k=8 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0 ∧
    a k=6+9*carry a (A-k) ∧
    carry a (k+1)=carry a (A-k) ∧ carry a (A-k)≤1 := by
  exact P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineFollowing.physical_one_eleven_following a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEPrevious hEPreviousBack hELow hAPrevious hAPreviousBack hALow hUL hUB hTL hTB hRL hRB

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
    (hEPrevious : e m=6) (hEPreviousBack : carry e (E-m)=0)
    (hELow : carry e (m+1)=0)
    (hAPrevious : a m=16) (hAPreviousBack : carry a (A-m)=1)
    (hALow : carry a (m+1)=1)
    (hUL : carry u (m+1)=1) (hUB : carry u (L-(m+1))=1)
    (hTL : carry (nextColumns u L) (m+1)=0)
    (hTB : carry (nextColumns u L) (L-(m+1))=1)
    (hRL : carry (nextColumns (nextColumns u L) L) (m+1)=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(m+1))=1) :
    let k := m+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    R k=9 ∧ Q k=0 ∧
    carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧
    carry u (k+1)=1 ∧ carry R (k+1)=1 ∧
    carry a (k+1)=carry a (A-k) ∧ carry a (A-k)≤1 ∧
    ((u k=14 ∧ T k=9 ∧ e k=8 ∧ a k=1+9*carry a (A-k) ∧
        carry e (E-k)=0 ∧ carry e (k+1)=0 ∧
        carry u (L-(k+1))=0 ∧ carry T (k+1)=0) ∨
     (u k=16 ∧ T k=14 ∧ e k=9 ∧ a k=2+9*carry a (A-k) ∧
        carry e (E-k)=1 ∧ carry e (E-(k+1))=1 ∧ carry e (k+1)=0 ∧
        carry u (L-(k+1))=1 ∧ carry T (k+1)=1)) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourSeventeenNineFollowing.physical_six_sixteen_following a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEPrevious hEPreviousBack hELow hAPrevious hAPreviousBack hALow hUL hUB hTL hTB hRL hRB
