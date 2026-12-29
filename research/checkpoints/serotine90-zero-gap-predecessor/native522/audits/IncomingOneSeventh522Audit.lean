import P196.Direct196Nongrowth.Earlier000SixteenOneSeventhObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection OverflowCarryNormalization
open SevenColumn (OverflowTail)
open P196.Direct196Nongrowth.Earlier000SixteenOneSeventhObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

example
    (v : Nat) (s : List Nat)
    (h : OverflowTail [11,11,13,5,9,v] s 16 1 1) : 9 ≤ v := by
  exact seven_eleven_eleven_thirteen_five_nine_seventh_lower v s h

example
    (t L : Nat) (d : Nat → Nat)
    (hL : 8 ≤ L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 = [7,11,11,13,5,9]) :
    9 ≤ columnSum d L 6 := by
  exact actual_seven_eleven_eleven_thirteen_five_nine_seventh_lower t L d hL hd hp

example
    (h g : Nat → Nat) (J : Nat)
    (hJ : 7 ≤ J) (hh : Admissible J h)
    (hFlat : carry h J = 0)
    (hPrefix : wordPrefix h 5 = [7,11,11,13,5])
    (hG4 : g 4 = 11) (hG5 : g 5 = 18)
    (hMap : ∀ i, i < J → nextColumns h J i = g i) :
    h 5 = 9 ∧ carry h (J - 6) = 0 ∧ carry h 6 = 0 ∧
      (9 ≤ h 6 → g 6 = 18) := by
  exact fixed_flat_sixth_and_seventh h g J hJ hh hFlat hPrefix hG4 hG5 hMap

example
    (f e c r bG sG sF bE sE sC sR : Nat)
    (hsG : sG ≤ 1) (hsF : sF ≤ 1) (hsE : sE ≤ 1)
    (hsC : sC ≤ 1) (hsR : sR ≤ 1)
    (hGB : bG = (18 + sG) / 10)
    (hGF : f = (18 + 1) % 10 + (18 + bG) % 10)
    (hFE : e = (f + 1) % 10 + (f + sF) % 10)
    (hEB : bE = (e + sE) / 10)
    (hEC : c = e % 10 + (4 + bE) % 10)
    (hCR : r = c % 10 + (c + sC) % 10)
    (hRB : 1 = (r + sR) / 10) : False := by
  exact sixteen_one_seventh_scalars f e c r bG sG sF bE sE sC sR hsG hsF hsE hsC hsR hGB hGF hFE hEB hEC hCR hRB

example
    (g f e c r : Nat → Nat) (J M C : Nat)
    (hJ : 7 ≤ J) (hJM : J + 1 = M) (hMC : M + 1 = C)
    (hg : Admissible J g) (hf : Admissible M f) (he : Admissible M e)
    (hc : Admissible C c) (hr : Admissible C r)
    (hGrowG : carry g J = 1) (hFlatF : carry f M = 0)
    (hGrowE : carry e M = 1) (hFlatC : carry c C = 0)
    (hGF : ∀ i, i < M → nextColumns g J i = f i)
    (hFE : ∀ i, i < M → nextColumns f M i = e i)
    (hEC : ∀ i, i < C → nextColumns e M i = c i)
    (hCR : ∀ i, i < C → nextColumns c C i = r i)
    (hPorts : (g 5 = 18 ∧ carry g (J - 5) = 1 ∧ carry g 6 = 1 ∧
    f 5 = 11 ∧ carry f (M - 6) = 1 ∧ carry f 6 = 1 ∧
    e 5 = 4 ∧ carry e (M - 5) = 0 ∧ carry e 6 = 0 ∧
    c 5 = 4 ∧ carry c (C - 5) = 0 ∧ carry c (C - 6) = 1 ∧ carry c 6 = 0 ∧
    r 5 = 9 ∧ carry r (C - 6) = 1 ∧ carry r 6 = 0))
    (hG6 : g 6 = 18) : False := by
  exact physical_sixteen_one_seventh_impossible g f e c r J M C hJ hJM hMC hg hf he hc hr hGrowG hFlatF hGrowE hFlatC hGF hFE hEC hCR hPorts hG6

#print axioms seven_eleven_eleven_thirteen_five_nine_seventh_lower
#print axioms actual_seven_eleven_eleven_thirteen_five_nine_seventh_lower
#print axioms fixed_flat_sixth_and_seventh
#print axioms sixteen_one_seventh_scalars
#print axioms physical_sixteen_one_seventh_impossible
