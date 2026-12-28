import FourReentryNoExit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineTwoTransition
open P196.Research.UniformNineEntry P196.Research.FutureNineFourTransition P196.Research.FourReentryNoExit
set_option autoImplicit false
set_option Elab.async false

example
    (P U : Nat → Nat) (W i : Nat)
    (hP : Admissible W P) (hi : i + 1 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hPi : P i = 2 ∨ P i = 11) :
    U (i + 1) ≤ 12 ∧ (U (i + 1) = 4 → P (i + 1) = 2 ∨ P (i + 1) = 11) := same_two_or_eleven_next_bound P U W i hP hi hGrowP hPU hPi

example
    (P U : Nat → Nat) (W i : Nat)
    (hP : Admissible W P) (hi : i + 1 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hPi : P i = 2 ∨ P i = 11) :
    U (i + 1) ≤ 12 ∧ (U (i + 1) = 4 → P (i + 1) = 2 ∨ P (i + 1) = 11) := same_two_or_eleven_next_bound P U W i hP hi hGrowP hPU hPi

#print axioms same_two_or_eleven_next_bound

example
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hLW : L = W + 1) (hi : i + 1 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hPi : P i = 2 ∨ P i = 11)
    (hRun : StateFrame U L i 4 9 9 0 1 0 1 0 1) :
    Q U L (i + 1) = 9 ∧
    (StateFrame U L (i + 1) 9 9 9 0 1 0 1 0 1 ∨
      StateFrame U L (i + 1) 12 4 9 0 1 0 0 0 1) := same_four_reentry_forces_nine P U W L i hP hU hT hR hQ hB hLW hi hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hRun

example
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hLW : L = W + 1) (hi : i + 1 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hPi : P i = 2 ∨ P i = 11)
    (hRun : (U i = 4 ∧ T U L i = 9 ∧ R U L i = 9 ∧
  carry U i = 0 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧
  carry U (L - (i + 1)) = 1 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
  carry (R U L) (L - (i + 1)) = 1 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0))) :
    Q U L (i + 1) = 9 ∧
    ((U (i + 1) = 9 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 9 ∧
  carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
  carry U (L - ((i + 1) + 1)) = 1 ∧ carry (T U L) (L - ((i + 1) + 1)) = 0 ∧
  carry (R U L) (L - ((i + 1) + 1)) = 1 ∧ ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) ∨
      (U (i + 1) = 12 ∧ T U L (i + 1) = 4 ∧ R U L (i + 1) = 9 ∧
  carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 1 ∧ carry (R U L) (i + 1) = 0 ∧
  carry U (L - ((i + 1) + 1)) = 0 ∧ carry (T U L) (L - ((i + 1) + 1)) = 0 ∧
  carry (R U L) (L - ((i + 1) + 1)) = 1 ∧ ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0))) := same_four_reentry_forces_nine P U W L i hP hU hT hR hQ hB hLW hi hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hRun

#print axioms same_four_reentry_forces_nine

example
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hLW : L = W + 1) (hi : i + 2 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hPi : P i = 2 ∨ P i = 11) (hRun : FourFrame U L i)
    (hU4 : U (i + 1) = 4) (hQ9 : Q U L (i + 1) = 9) :
    Q U L (i + 2) = 9 ∧
    (StateFrame U L (i + 2) 9 9 9 0 1 0 1 0 1 ∨
      StateFrame U L (i + 2) 12 4 9 0 1 0 0 0 1) := same_four_frame_four_port_continues_nine P U W L i hP hU hT hR hQ hB hLW hi hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hRun hU4 hQ9

example
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hLW : L = W + 1) (hi : i + 2 < W) (hGrowP : carry P W = 1)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hPi : P i = 2 ∨ P i = 11) (hRun : (U i = 4 ∧ T U L i = 9 ∧ R U L i = 9 ∧
  carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧
  carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
  carry (R U L) (L - (i + 1)) = 1 ∧ ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0)))
    (hU4 : U (i + 1) = 4) (hQ9 : Q U L (i + 1) = 9) :
    Q U L (i + 2) = 9 ∧
    ((U (i + 2) = 9 ∧ T U L (i + 2) = 9 ∧ R U L (i + 2) = 9 ∧
  carry U (i + 2) = 0 ∧ carry (T U L) (i + 2) = 1 ∧ carry (R U L) (i + 2) = 0 ∧
  carry U (L - ((i + 2) + 1)) = 1 ∧ carry (T U L) (L - ((i + 2) + 1)) = 0 ∧
  carry (R U L) (L - ((i + 2) + 1)) = 1 ∧ ((Q U L) (i + 2) = 9 ∧ carry (Q U L) (i + 2) = 0 ∧ carry (Q U L) (L - (i + 2)) = 1 ∧
  nextColumns (Q U L) L (i + 2) = 9 ∧ carry (nextColumns (Q U L) L) (i + 2) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 2) = 0)) ∨
      (U (i + 2) = 12 ∧ T U L (i + 2) = 4 ∧ R U L (i + 2) = 9 ∧
  carry U (i + 2) = 0 ∧ carry (T U L) (i + 2) = 1 ∧ carry (R U L) (i + 2) = 0 ∧
  carry U (L - ((i + 2) + 1)) = 0 ∧ carry (T U L) (L - ((i + 2) + 1)) = 0 ∧
  carry (R U L) (L - ((i + 2) + 1)) = 1 ∧ ((Q U L) (i + 2) = 9 ∧ carry (Q U L) (i + 2) = 0 ∧ carry (Q U L) (L - (i + 2)) = 1 ∧
  nextColumns (Q U L) L (i + 2) = 9 ∧ carry (nextColumns (Q U L) L) (i + 2) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 2) = 0))) := same_four_frame_four_port_continues_nine P U W L i hP hU hT hR hQ hB hLW hi hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hRun hU4 hQ9

#print axioms same_four_frame_four_port_continues_nine

