import P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTen
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (u : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=1)
    (hTB : carry (nextColumns u L) (L-i)=1) :
    14≤u i := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTen.actual_one_low_two_reflected_carries_lower_fourteen u L i hu hi hU0 hUL hUB hTB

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
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=1)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hTTwo : carry (nextColumns u L) 2=1)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L i=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=14) :
    u i≠10 := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTen.physical_eight_seventeen_zero_one_one_not_ten e u E L i he hu hEL heg heu hi0 hiE hPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hTTwo hCover

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTen.actual_one_low_two_reflected_carries_lower_fourteen
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTen.physical_eight_seventeen_zero_one_one_not_ten
