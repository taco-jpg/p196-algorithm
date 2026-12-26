import P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTwelve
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
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0) :
    u i≤1 := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTwelve.actual_one_zero_zero_backs_upper_one u L i hu hi hU0 hT0 hUL hUB hTL hTB hRB

example
    (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hiE : i<E)
    (hPrevious : e (i-1)=8+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=1)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hTTwo : carry (nextColumns u L) 2=1) :
    u i≠12 := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTwelve.physical_eight_seventeen_zero_one_one_not_twelve e u E L i he hu hEL heg heu hi0 hiE hPrevious hELow hU0 hT0 hUL hUB hTL hTB hRB hTTwo

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTwelve.actual_one_zero_zero_backs_upper_one
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTwelve.physical_eight_seventeen_zero_one_one_not_twelve
