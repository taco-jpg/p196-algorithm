import SixHigh100SamePredecessorExclusion
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
theorem literal_same_six_high100_excluded
    (P U : Nat → Nat) (W L i : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L ((nextColumns U L))) (hR : Admissible L ((nextColumns (nextColumns U L) L)))
    (hQ : Admissible L ((nextColumns (nextColumns (nextColumns U L) L) L)))
    (hB : Admissible (L+1) (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0) (hcT : carry ((nextColumns U L)) L=0)
    (hcR : carry ((nextColumns (nextColumns U L) L)) L=0) (hcQ : carry ((nextColumns (nextColumns (nextColumns U L) L) L)) L=1)
    (hcB : carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)=0)
    (hcC : carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) (L+1) j≤9)
    (hi : i+1<W) (hPi : P i=2 ∨ P i=11) (hPl : carry P i=0)
    (hQi : (nextColumns (nextColumns (nextColumns U L) L) L) i=6)
    (hUl : carry U (i+1)=0) (hTl : carry ((nextColumns U L)) (i+1)=1)
    (hRl : carry ((nextColumns (nextColumns U L) L)) (i+1)=1)
    (hUh : carry U (L-(i+1))=1)
    (hTh : carry ((nextColumns U L)) (L-(i+1))=0)
    (hRh : carry ((nextColumns (nextColumns U L) L)) (L-(i+1))=0)
    (hBl : carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (i+1)=1)
    (hCl : carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) (i+1)=1)
    (hBh : carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-(i+1))=0)
    (hCh : carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-(i+1))=0) :
    False := by
  exact P196.Research.SixHigh100SamePredecessorExclusion.same_six_high100_excluded P U W L i hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hi hPi hPl hQi hUl hTl hRl hUh hTh hRh hBl hCl hBh hCh
#print axioms literal_same_six_high100_excluded

theorem literal_same_actual_head_six_high100_excluded
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L ((nextColumns U L))) (hR : Admissible L ((nextColumns (nextColumns U L) L)))
    (hQ : Admissible L ((nextColumns (nextColumns (nextColumns U L) L) L)))
    (hB : Admissible (L+1) (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L))
    (_hWV : W=V+1) (hLW : L=W+1)
    (hGrowA : carry A V=1)
    (hAP : ∀ j, j<V+1 → nextColumns A V j=P j)
    (hA0 : A 0=9) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hcU : carry U L=0) (hcT : carry ((nextColumns U L)) L=0)
    (hcR : carry ((nextColumns (nextColumns U L) L)) L=0) (hcQ : carry ((nextColumns (nextColumns (nextColumns U L) L) L)) L=1)
    (hcB : carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)=0)
    (hcC : carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) (L+1) j≤9)
    (hi : i+1<W) (hPi : P i=2 ∨ P i=11) (hPl : carry P i=0)
    (hQi : (nextColumns (nextColumns (nextColumns U L) L) L) i=6)
    (hUl : carry U (i+1)=0) (hTl : carry ((nextColumns U L)) (i+1)=1)
    (hRl : carry ((nextColumns (nextColumns U L) L)) (i+1)=1)
    (hUh : carry U (L-(i+1))=1)
    (hTh : carry ((nextColumns U L)) (L-(i+1))=0)
    (hRh : carry ((nextColumns (nextColumns U L) L)) (L-(i+1))=0)
    (hBl : carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (i+1)=1)
    (hCl : carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) (i+1)=1)
    (hBh : carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-(i+1))=0)
    (hCh : carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-(i+1))=0) :
    False := by
  exact P196.Research.SixHigh100SamePredecessorExclusion.same_actual_head_six_high100_excluded A P U V W L i hA hP hU hT hR hQ hB _hWV hLW hGrowA hAP hA0 hGrowP hPU hcU hcT hcR hcQ hcB hcC hsmall hi hPi hPl hQi hUl hTl hRl hUh hTh hRh hBl hCl hBh hCh
#print axioms literal_same_actual_head_six_high100_excluded
