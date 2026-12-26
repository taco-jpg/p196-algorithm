import P196.Direct196Nongrowth.ElevenFiveFourMirroredNext
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (a e u : Nat → Nat) (A E L k : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ p, p<E → nextColumns a A p=e p)
    (heu : ∀ p, p<L → nextColumns e E p=u p)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : k+1<A)
    (hEPrevious : e k=8) (hEBack : carry e (E-k)=0)
    (hELow : carry e (k+1)=0)
    (hAPrevious : a k=3+9*carry a (A-k))
    (hALow : carry a (k+1)=carry a (A-k))
    (hUL : carry u (k+1)=0) (hUB : carry u (L-(k+1))=1)
    (hTL : carry (nextColumns u L) (k+1)=1)
    (hTB : carry (nextColumns u L) (L-(k+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (k+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(k+1))=1)
    (hQ9 : nextColumns (nextColumns (nextColumns u L) L) L (k+1)=9) :
    let p := k+1
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let gamma := carry a (A-k)
    let back := carry a (A-p)
    Q p=9 ∧ (let T := nextColumns u L; let R := nextColumns T L; let eta := carry u (L-(p+1)); let theta := carry T (L-(p+1)); let phi := carry R (L-(p+1)); (u p=9 ∧ T p=9 ∧ R p=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry u (p+1)=0 ∧ carry T (p+1)=1 ∧ carry R (p+1)=0) ∨ (u p=12 ∧ T p=4 ∧ R p=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 ∧ carry u (p+1)=1 ∧ carry T (p+1)=0 ∧ carry R (p+1)=0) ∨ (u p=13 ∧ T p=6 ∧ R p=14 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ carry u (p+1)=1 ∧ carry T (p+1)=0 ∧ carry R (p+1)=1) ∨ (u p=14 ∧ T p=9 ∧ R p=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry u (p+1)=1 ∧ carry T (p+1)=1 ∧ carry R (p+1)=0)) ∧
    2≤e p ∧ e p≤13 ∧ back≤1 ∧ gamma≤1 ∧ (a k=3 ∨ a k=12) ∧
    ((u p=9 ∧ e p=10 ∧ a p=7+9*back ∧ carry a (p+1)=back ∧
        carry e (E-p)=1 ∧ carry e (p+1)=1) ∨
     (u p=12 ∧ e p=4 ∧ a p=1+9*back ∧ carry a (p+1)=back ∧
        carry e (E-p)=0 ∧ carry e (p+1)=0) ∨
     (u p=12 ∧ e p=13 ∧ a p=9 ∧ back=1 ∧ carry a (p+1)=0 ∧
        carry a (A-(p+1))=1 ∧ gamma=0 ∧ a k=3 ∧
        carry e (E-p)=1 ∧ carry e (p+1)=1) ∨
     (u p=13 ∧ e p=5 ∧ a p=2+9*back ∧ carry a (p+1)=back ∧
        carry e (E-p)=0 ∧ carry e (p+1)=0) ∨
     (u p=14 ∧ e p=6 ∧ a p=3+9*back ∧ carry a (p+1)=back ∧
        carry e (E-p)=0 ∧ carry e (p+1)=0)) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredNext.physical_mirrored_incoming_next_profile a e u A E L k ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEPrevious hEBack hELow hAPrevious hALow hUL hUB hTL hTB hRL hRB hQ9

example
    (e u : Nat → Nat) (E L p t : Nat)
    (he : Admissible E e) (hu : Admissible L u) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ r, r<L → nextColumns e E r=u r)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hp0 : 1≤p) (hRoom : p+2<E)
    (hPrevious : e (p-1)=8) (hELow : carry e p=0)
    (hEBackPrevious : carry e (E-(p-1))=0)
    (hEAliases : (e p=4 ∧ carry e (E-p)=0) ∨
      (e p=13 ∧ carry e (E-p)=1))
    (hUTwelve : u p=12)
    (hUL : carry u p=0) (hUB : carry u (L-p)=1)
    (hTL : carry (nextColumns u L) p=1)
    (hTB : carry (nextColumns u L) (L-p)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) p=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-p)=1)
    (hBefore : p<t)
    (hNine : ∀ r, p≤r → r<t →
      nextColumns (nextColumns (nextColumns u L) L) L r=9) :
    t≤p+2 ∧ (e p=4 → t=p+1) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredNext.physical_mirrored_twelve_exit_bound e u E L p t he hu hEL heg heu hU0 hT0 hR0 hp0 hRoom hPrevious hELow hEBackPrevious hEAliases hUTwelve hUL hUB hTL hTB hRL hRB hBefore hNine

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredNext.physical_mirrored_incoming_next_profile
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredNext.physical_mirrored_twelve_exit_bound
