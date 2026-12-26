import P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenFollowing
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (u : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hULow : carry u i=0) (hUBack : carry u (L-i)=1)
    (hTLow : carry (nextColumns u L) i=1)
    (hTBack : carry (nextColumns u L) (L-i)=0)
    (hRLow : carry (nextColumns (nextColumns u L) L) i=1)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hLower : 9≤u i) (hUpper : u i≤11)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L i=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧ carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0 ∧ carry u (i+1)=0 ∧ carry T (i+1)=1 ∧ carry R (i+1)=1) ∨
    (u i=10 ∧ T i=1 ∧ R i=4 ∧ Q i=9 ∧ carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=0 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0) ∨
    (u i=10 ∧ T i=1 ∧ R i=4 ∧ Q i=10 ∧ carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=1 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0) ∨
    (u i=11 ∧ T i=2 ∧ R i=5 ∧ Q i=11 ∧ carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0) ∨
    (u i=11 ∧ T i=2 ∧ R i=6 ∧ Q i=14 ∧ carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=1 ∧ carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenFollowing.physical_low_zero_one_one_back_one_zero_zero u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack hLower hUpper hCover

example
    (a e u : Nat → Nat) (A E L r : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ v, v<E → nextColumns a A v=e v)
    (heu : ∀ v, v<L → nextColumns e E v=u v)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : r+1<A)
    (hUL : carry u (r+1)=0) (hUB : carry u (L-(r+1))=1)
    (hTL : carry (nextColumns u L) (r+1)=1)
    (hTB : carry (nextColumns u L) (L-(r+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (r+1)=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(r+1))=0)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L (r+1)=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L (r+1)=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L (r+1)=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L (r+1)=14)
    (hIncoming :
      (e r=1 ∧ carry e (E-r)=0 ∧ carry e (r+1)=0 ∧
      a r=0 ∧ carry a (A-r)=0 ∧ carry a (r+1)=0) ∨
    (e r=1 ∧ carry e (E-r)=0 ∧ carry e (r+1)=0 ∧
      a r=9 ∧ carry a (A-r)=1 ∧ carry a (A-(r+1))=1 ∧ carry a (r+1)=1) ∨
    (e r=10 ∧ carry e (E-r)=1 ∧ carry e (r+1)=1 ∧
      a r=9 ∧ carry a (A-r)=0 ∧ carry a (A-(r+1))=0 ∧ carry a (r+1)=0) ∨
    (e r=10 ∧ carry e (E-r)=1 ∧ carry e (r+1)=1 ∧
      a r=18 ∧ carry a (A-r)=1 ∧ carry a (r+1)=1) ∨
    (e r=1 ∧ carry e (E-r)=0 ∧ carry e (r+1)=0 ∧
      a r=11 ∧ carry a (A-r)=1 ∧ carry a (r+1)=1)) :
    let s := r+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let b := carry a (A-s)
    let c := carry a (A-(s+1))
    let ell := carry a (s+1)
    9≤u s ∧ u s≤11 ∧
    ((u s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9 ∧ carry u (L-(s+1))=1 ∧ carry T (L-(s+1))=0 ∧ carry R (L-(s+1))=0 ∧ carry u (s+1)=0 ∧ carry T (s+1)=1 ∧ carry R (s+1)=1) ∨
    (u s=10 ∧ T s=1 ∧ R s=4 ∧ Q s=9 ∧ carry u (L-(s+1))=1 ∧ carry T (L-(s+1))=1 ∧ carry R (L-(s+1))=0 ∧ carry u (s+1)=1 ∧ carry T (s+1)=0 ∧ carry R (s+1)=0) ∨
    (u s=10 ∧ T s=1 ∧ R s=4 ∧ Q s=10 ∧ carry u (L-(s+1))=1 ∧ carry T (L-(s+1))=1 ∧ carry R (L-(s+1))=1 ∧ carry u (s+1)=1 ∧ carry T (s+1)=0 ∧ carry R (s+1)=0) ∨
    (u s=11 ∧ T s=2 ∧ R s=5 ∧ Q s=11 ∧ carry u (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧ carry R (L-(s+1))=0 ∧ carry u (s+1)=1 ∧ carry T (s+1)=0 ∧ carry R (s+1)=0) ∨
    (u s=11 ∧ T s=2 ∧ R s=6 ∧ Q s=14 ∧ carry u (L-(s+1))=0 ∧ carry T (L-(s+1))=1 ∧ carry R (L-(s+1))=1 ∧ carry u (s+1)=1 ∧ carry T (s+1)=0 ∧ carry R (s+1)=0)) ∧
    (((e r=1 ∧ carry e (E-r)=0 ∧ carry e s=0 ∧
      a r=0 ∧ carry a (A-r)=0 ∧ carry a s=0) ∧
      ((e s=8 ∧ carry e (E-s)=0 ∧ carry e (s+1)=0 ∧ u s=9) ∨
    (e s=9 ∧ carry e (E-s)=0 ∧ carry e (E-(s+1))=0 ∧ carry e (s+1)=0 ∧ u s=10) ∨
    (e s=9 ∧ carry e (E-s)=1 ∧ carry e (E-(s+1))=1 ∧ carry e (s+1)=0 ∧ u s=11)) ∧
      (u s=9 → a s=8+9*b ∧ ell=b) ∧
      ((u s=10 ∨ u s=11) →
        ((a s=9 ∧ b=0 ∧ c=0 ∧ ell=0) ∨
         (a s=18 ∧ b=1 ∧ ell=1)))) ∨
    ((e r=1 ∧ carry e (E-r)=0 ∧ carry e s=0 ∧
      a r=9 ∧ carry a (A-r)=1 ∧ carry a (A-s)=1 ∧ carry a s=1) ∧
      ((e s=8 ∧ carry e (E-s)=0 ∧ carry e (s+1)=0 ∧ u s=9) ∨
    (e s=9 ∧ carry e (E-s)=0 ∧ carry e (E-(s+1))=0 ∧ carry e (s+1)=0 ∧ u s=10) ∨
    (e s=9 ∧ carry e (E-s)=1 ∧ carry e (E-(s+1))=1 ∧ carry e (s+1)=0 ∧ u s=11)) ∧
      (u s=9 → a s=17 ∧ ell=1) ∧
      ((u s=10 ∨ u s=11) → a s=18 ∧ ell=1)) ∨
    ((e r=10 ∧ carry e (E-r)=1 ∧ carry e s=1 ∧
      a r=9 ∧ carry a (A-r)=0 ∧ carry a (A-s)=0 ∧ carry a s=0) ∧
      ((u s=9 ∧ e s=17 ∧ carry e (E-s)=1 ∧ carry e (s+1)=1 ∧
          a s=8 ∧ b=0 ∧ ell=0) ∨
       (u s=10 ∧ e s=18 ∧ carry e (E-s)=1 ∧ carry e (s+1)=1 ∧
          a s=9 ∧ b=0 ∧ c=0 ∧ ell=0))) ∨
    ((e r=10 ∧ carry e (E-r)=1 ∧ carry e s=1 ∧
      a r=18 ∧ carry a (A-r)=1 ∧ carry a s=1) ∧
      ((u s=9 ∧ e s=8 ∧ carry e (E-s)=0 ∧ carry e (s+1)=0 ∧
          a s=9 ∧ b=0 ∧ c=0 ∧ ell=1) ∨
       (u s=9 ∧ e s=17 ∧ carry e (E-s)=1 ∧ carry e (s+1)=1 ∧
          a s=8+9*b ∧ ell=b) ∨
       (u s=10 ∧ e s=18 ∧ carry e (E-s)=1 ∧ carry e (s+1)=1 ∧
          a s=18 ∧ b=1 ∧ ell=1))) ∨
    ((e r=1 ∧ carry e (E-r)=0 ∧ carry e s=0 ∧
      a r=11 ∧ carry a (A-r)=1 ∧ carry a s=1) ∧
      ((e s=8 ∧ carry e (E-s)=0 ∧ carry e (s+1)=0 ∧ u s=9) ∨
    (e s=9 ∧ carry e (E-s)=0 ∧ carry e (E-(s+1))=0 ∧ carry e (s+1)=0 ∧ u s=10) ∨
    (e s=9 ∧ carry e (E-s)=1 ∧ carry e (E-(s+1))=1 ∧ carry e (s+1)=0 ∧ u s=11)) ∧
      (u s=9 → a s=6+9*b ∧ ell=b) ∧
      ((u s=10 ∨ u s=11) → a s=7+9*b ∧ ell=b))) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenFollowing.physical_mirrored_thirteen_following a e u A E L r ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hUL hUB hTL hTB hRL hRB hCover hIncoming

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenFollowing.physical_low_zero_one_one_back_one_zero_zero
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenFollowing.physical_mirrored_thirteen_following
