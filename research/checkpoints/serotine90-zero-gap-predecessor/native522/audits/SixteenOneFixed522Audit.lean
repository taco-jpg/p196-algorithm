import P196.Direct196Nongrowth.Earlier000SixteenOneSixth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000SixteenOneSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

example
    (g f e c r bG sG sF sE sC sR : Nat)
    (hG : g ≤ 18) (hbG : bG ≤ 1) (hsG : sG ≤ 1)
    (hsF : sF ≤ 1) (hsE : sE ≤ 1) (hsC : sC ≤ 1) (hsR : sR ≤ 1)
    (hGBack : bG = (g + sG) / 10)
    (hGF : f = (g + 1) % 10 + (11 + bG) % 10)
    (hFBack : 1 = (f + sF) / 10)
    (hFE : e = (f + 1) % 10 + (f + sF) % 10)
    (hEC : c = e % 10 + ((e + sE) / 10) % 10)
    (hCR : r = c % 10 + (c + sC) % 10)
    (hRBack : 1 = (r + sR) / 10) :
    g = 18 ∧ bG = 1 ∧ f = 11 ∧ sF = 1 ∧
    e = 4 ∧ c = 4 ∧ sC = 1 ∧ r = 9 ∧ sR = 1 := by
  exact one_sixteen_sixth_scalars g f e c r bG sG sF sE sC sR hG hbG hsG hsF hsE hsC hsR hGBack hGF hFBack hFE hEC hCR hRBack

example
    (g f e c r : Nat → Nat) (J M C : Nat)
    (hJ : 6 ≤ J) (hJM : J + 1 = M) (hMC : M + 1 = C)
    (hg : Admissible J g) (hf : Admissible M f) (he : Admissible M e)
    (hc : Admissible C c) (hr : Admissible C r)
    (hGrowG : carry g J = 1) (hFlatF : carry f M = 0)
    (hGrowE : carry e M = 1) (hFlatC : carry c C = 0)
    (hG4 : g 4 = 11) (hGLow5 : carry g 5 = 1)
    (hFPorts : (f 4 + 1 = 10 ∧ carry f 5 = 1 ∧ carry f (M - 5) = 1 ∧
      ((1 = 0 ∧ f 4 = 10) ∨ (1 = 1 ∧ f 4 = 9))))
    (hE4 : e 4 = 0) (hELow5 : carry e 5 = 0)
    (hCLow5 : carry c 5 = 0) (hRLow5 : carry r 5 = 0)
    (hRBack5 : carry r (C - 5) = 1)
    (hGF : ∀ i, i < M → nextColumns g J i = f i)
    (hFE : ∀ i, i < M → nextColumns f M i = e i)
    (hEC : ∀ i, i < C → nextColumns e M i = c i)
    (hCR : ∀ i, i < C → nextColumns c C i = r i) :
    (f 4 + 1 = 10 ∧ carry f 5 = 1 ∧ carry f (M - 5) = 1 ∧
      ((1 = 0 ∧ f 4 = 10) ∨ (1 = 1 ∧ f 4 = 9))) ∧ (g 5 = 18 ∧ carry g (J - 5) = 1 ∧ carry g 6 = 1 ∧
    f 5 = 11 ∧ carry f (M - 6) = 1 ∧ carry f 6 = 1 ∧
    e 5 = 4 ∧ carry e (M - 5) = 0 ∧ carry e 6 = 0 ∧
    c 5 = 4 ∧ carry c (C - 5) = 0 ∧ carry c (C - 6) = 1 ∧ carry c 6 = 0 ∧
    r 5 = 9 ∧ carry r (C - 6) = 1 ∧ carry r 6 = 0) := by
  exact physical_one_sixteen_sixth g f e c r J M C hJ hJM hMC hg hf he hc hr hGrowG hFlatF hGrowE hFlatC hG4 hGLow5 hFPorts hE4 hELow5 hCLow5 hRLow5 hRBack5 hGF hFE hEC hCR

#print axioms one_sixteen_sixth_scalars
#print axioms physical_one_sixteen_sixth
