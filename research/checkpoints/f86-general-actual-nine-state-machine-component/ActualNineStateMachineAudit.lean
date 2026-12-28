import ActualNineStateMachine
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineTwoTransition
open P196.Research.UniformNineEntry P196.Research.FutureNineFourTransition P196.Research.ActualNineStateMachine
set_option autoImplicit false
set_option Elab.async false

example
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hi : i < V)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hFrame : Frame (Q U L) L i) :
    ObservedValid A P U V W L i := same_actual_nine_state A P U V W L i hA hP hU hT hR hWV hLW hi hU0 hT0 hR0 hFrame

example
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hi : i < V)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hFrame : ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0)) :
    (((((A (i))) ≤ 18 ∧
  ((P (i))) ≤ 18 ∧
  ((U (i))) ≤ 18 ∧
  ((T U L (i))) ≤ 18 ∧
  ((R U L (i))) ≤ 18 ∧
  ((carry A ((i) + 1))) ≤ 1 ∧
  ((carry A (V - ((i) + 1)))) ≤ 1 ∧
  ((carry P ((i) + 1))) ≤ 1 ∧
  ((carry P (W - ((i) + 1)))) ≤ 1 ∧
  ((carry U (i))) ≤ 1 ∧
  ((carry (T U L) (i))) ≤ 1 ∧
  ((carry (R U L) (i))) ≤ 1 ∧
  ((carry U (L - ((i) + 1)))) ≤ 1 ∧
  ((carry (T U L) (L - ((i) + 1)))) ≤ 1 ∧
  ((carry (R U L) (L - ((i) + 1)))) ≤ 1) ∧
  (T U L (i)) = ((U (i)) + (carry U (i))) % 10 + ((U (i)) + (carry U (L - ((i) + 1)))) % 10 ∧
  (R U L (i)) = ((T U L (i)) + (carry (T U L) (i))) % 10 + ((T U L (i)) + (carry (T U L) (L - ((i) + 1)))) % 10 ∧
  9 = ((R U L (i)) + (carry (R U L) (i))) % 10 + ((R U L (i)) + (carry (R U L) (L - ((i) + 1)))) % 10)) := same_actual_nine_state A P U V W L i hA hP hU hT hR hWV hLW hi hU0 hT0 hR0 hFrame

#print axioms same_actual_nine_state

example
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hi : i + 1 < V) (hFrame : Frame (Q U L) L i) :
    ObservedValid A P U V W L i ∧ ObservedBound A P U V W L (i + 1) ∧
    ObservedStep A P U V W L i ∧
    (Q U L (i + 1) = 9 ∨ Q U L (i + 1) = 14 ∨
      Q U L (i + 1) = 15 ∨ Q U L (i + 1) = 16) ∧
    (Q U L (i + 1) = 9 →
      ObservedValid A P U V W L (i + 1) ∧ Frame (Q U L) L (i + 1)) := same_actual_nine_machine_step A P U V W L i hA hP hU hT hR hWV hLW hQ hB hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hi hFrame

example
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hi : i + 1 < V) (hFrame : ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0)) :
    (((((A (i))) ≤ 18 ∧
  ((P (i))) ≤ 18 ∧
  ((U (i))) ≤ 18 ∧
  ((T U L (i))) ≤ 18 ∧
  ((R U L (i))) ≤ 18 ∧
  ((carry A ((i) + 1))) ≤ 1 ∧
  ((carry A (V - ((i) + 1)))) ≤ 1 ∧
  ((carry P ((i) + 1))) ≤ 1 ∧
  ((carry P (W - ((i) + 1)))) ≤ 1 ∧
  ((carry U (i))) ≤ 1 ∧
  ((carry (T U L) (i))) ≤ 1 ∧
  ((carry (R U L) (i))) ≤ 1 ∧
  ((carry U (L - ((i) + 1)))) ≤ 1 ∧
  ((carry (T U L) (L - ((i) + 1)))) ≤ 1 ∧
  ((carry (R U L) (L - ((i) + 1)))) ≤ 1) ∧
  (T U L (i)) = ((U (i)) + (carry U (i))) % 10 + ((U (i)) + (carry U (L - ((i) + 1)))) % 10 ∧
  (R U L (i)) = ((T U L (i)) + (carry (T U L) (i))) % 10 + ((T U L (i)) + (carry (T U L) (L - ((i) + 1)))) % 10 ∧
  9 = ((R U L (i)) + (carry (R U L) (i))) % 10 + ((R U L (i)) + (carry (R U L) (L - ((i) + 1)))) % 10)) ∧ (((A ((i + 1))) ≤ 18 ∧
  (P ((i + 1))) ≤ 18 ∧
  (U ((i + 1))) ≤ 18 ∧
  (T U L ((i + 1))) ≤ 18 ∧
  (R U L ((i + 1))) ≤ 18 ∧
  (carry A (((i + 1)) + 1)) ≤ 1 ∧
  (carry A (V - (((i + 1)) + 1))) ≤ 1 ∧
  (carry P (((i + 1)) + 1)) ≤ 1 ∧
  (carry P (W - (((i + 1)) + 1))) ≤ 1 ∧
  (carry U ((i + 1))) ≤ 1 ∧
  (carry (T U L) ((i + 1))) ≤ 1 ∧
  (carry (R U L) ((i + 1))) ≤ 1 ∧
  (carry U (L - (((i + 1)) + 1))) ≤ 1 ∧
  (carry (T U L) (L - (((i + 1)) + 1))) ≤ 1 ∧
  (carry (R U L) (L - (((i + 1)) + 1))) ≤ 1)) ∧
    (((carry A ((i + 1) + 1)) = ((A (i + 1)) + (carry A ((i) + 1))) / 10 ∧
  (carry A (V - ((i) + 1))) = ((A (i + 1)) + (carry A (V - ((i + 1) + 1)))) / 10 ∧
  (P (i + 1)) = ((A (i + 1)) + (carry A ((i) + 1))) % 10 + ((A (i)) + (carry A (V - ((i) + 1)))) % 10 ∧
  (carry P ((i + 1) + 1)) = ((P (i + 1)) + (carry P ((i) + 1))) / 10 ∧
  (carry P (W - ((i) + 1))) = ((P (i + 1)) + (carry P (W - ((i + 1) + 1)))) / 10 ∧
  (U (i + 1)) = ((P (i + 1)) + (carry P ((i) + 1))) % 10 + ((P (i)) + (carry P (W - ((i) + 1)))) % 10 ∧
  (carry U (i + 1)) = ((U (i)) + (carry U (i))) / 10 ∧
  (carry (T U L) (i + 1)) = ((T U L (i)) + (carry (T U L) (i))) / 10 ∧
  (carry (R U L) (i + 1)) = ((R U L (i)) + (carry (R U L) (i))) / 10 ∧
  (carry U (L - ((i) + 1))) = ((U (i + 1)) + (carry U (L - ((i + 1) + 1)))) / 10 ∧
  (carry (T U L) (L - ((i) + 1))) = ((T U L (i + 1)) + (carry (T U L) (L - ((i + 1) + 1)))) / 10 ∧
  (carry (R U L) (L - ((i) + 1))) = ((R U L (i + 1)) + (carry (R U L) (L - ((i + 1) + 1)))) / 10 ∧
  (T U L (i + 1)) = ((U (i + 1)) + (carry U (i + 1))) % 10 + ((U (i + 1)) + (carry U (L - ((i + 1) + 1)))) % 10 ∧
  (R U L (i + 1)) = ((T U L (i + 1)) + (carry (T U L) (i + 1))) % 10 + ((T U L (i + 1)) + (carry (T U L) (L - ((i + 1) + 1)))) % 10 ∧
  (Q U L (i + 1)) = ((R U L (i + 1)) + (carry (R U L) (i + 1))) % 10 + ((R U L (i + 1)) + (carry (R U L) (L - ((i + 1) + 1)))) % 10)) ∧
    (Q U L (i + 1) = 9 ∨ Q U L (i + 1) = 14 ∨
      Q U L (i + 1) = 15 ∨ Q U L (i + 1) = 16) ∧
    (Q U L (i + 1) = 9 →
      (((((A ((i + 1)))) ≤ 18 ∧
  ((P ((i + 1)))) ≤ 18 ∧
  ((U ((i + 1)))) ≤ 18 ∧
  ((T U L ((i + 1)))) ≤ 18 ∧
  ((R U L ((i + 1)))) ≤ 18 ∧
  ((carry A (((i + 1)) + 1))) ≤ 1 ∧
  ((carry A (V - (((i + 1)) + 1)))) ≤ 1 ∧
  ((carry P (((i + 1)) + 1))) ≤ 1 ∧
  ((carry P (W - (((i + 1)) + 1)))) ≤ 1 ∧
  ((carry U ((i + 1)))) ≤ 1 ∧
  ((carry (T U L) ((i + 1)))) ≤ 1 ∧
  ((carry (R U L) ((i + 1)))) ≤ 1 ∧
  ((carry U (L - (((i + 1)) + 1)))) ≤ 1 ∧
  ((carry (T U L) (L - (((i + 1)) + 1)))) ≤ 1 ∧
  ((carry (R U L) (L - (((i + 1)) + 1)))) ≤ 1) ∧
  (T U L ((i + 1))) = ((U ((i + 1))) + (carry U ((i + 1)))) % 10 + ((U ((i + 1))) + (carry U (L - (((i + 1)) + 1)))) % 10 ∧
  (R U L ((i + 1))) = ((T U L ((i + 1))) + (carry (T U L) ((i + 1)))) % 10 + ((T U L ((i + 1))) + (carry (T U L) (L - (((i + 1)) + 1)))) % 10 ∧
  9 = ((R U L ((i + 1))) + (carry (R U L) ((i + 1)))) % 10 + ((R U L ((i + 1))) + (carry (R U L) (L - (((i + 1)) + 1)))) % 10)) ∧ ((Q U L) (i + 1) = 9 ∧ carry (Q U L) (i + 1) = 0 ∧ carry (Q U L) (L - (i + 1)) = 1 ∧
  nextColumns (Q U L) L (i + 1) = 9 ∧ carry (nextColumns (Q U L) L) (i + 1) = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (i + 1) = 0)) := same_actual_nine_machine_step A P U V W L i hA hP hU hT hR hWV hLW hQ hB hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hi hFrame

#print axioms same_actual_nine_machine_step

example
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hi : i < V) (hFrame : Frame (Q U L) L i) :
    ∃ j, i < j ∧ j < L ∧
      (∀ k, i ≤ k → k < j → Frame (Q U L) L k) ∧
      (Q U L j = 14 ∨ Q U L j = 15 ∨ Q U L j = 16) ∧
      (∀ k, i ≤ k → k < j → k + 1 < V →
        ObservedValid A P U V W L k ∧ ObservedBound A P U V W L (k + 1) ∧
        ObservedStep A P U V W L k) := same_actual_first_exit_has_machine_trace A P U V W L i hA hP hU hT hR hWV hLW hQ hB hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hi hFrame

example
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hi : i < V) (hFrame : ((Q U L) i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧
  nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0)) :
    ∃ j, i < j ∧ j < L ∧
      (∀ k, i ≤ k → k < j → ((Q U L) k = 9 ∧ carry (Q U L) k = 0 ∧ carry (Q U L) (L - k) = 1 ∧
  nextColumns (Q U L) L k = 9 ∧ carry (nextColumns (Q U L) L) k = 1 ∧
  carry (nextColumns (nextColumns (Q U L) L) (L + 1)) k = 0)) ∧
      (Q U L j = 14 ∨ Q U L j = 15 ∨ Q U L j = 16) ∧
      (∀ k, i ≤ k → k < j → k + 1 < V →
        (((((A (k))) ≤ 18 ∧
  ((P (k))) ≤ 18 ∧
  ((U (k))) ≤ 18 ∧
  ((T U L (k))) ≤ 18 ∧
  ((R U L (k))) ≤ 18 ∧
  ((carry A ((k) + 1))) ≤ 1 ∧
  ((carry A (V - ((k) + 1)))) ≤ 1 ∧
  ((carry P ((k) + 1))) ≤ 1 ∧
  ((carry P (W - ((k) + 1)))) ≤ 1 ∧
  ((carry U (k))) ≤ 1 ∧
  ((carry (T U L) (k))) ≤ 1 ∧
  ((carry (R U L) (k))) ≤ 1 ∧
  ((carry U (L - ((k) + 1)))) ≤ 1 ∧
  ((carry (T U L) (L - ((k) + 1)))) ≤ 1 ∧
  ((carry (R U L) (L - ((k) + 1)))) ≤ 1) ∧
  (T U L (k)) = ((U (k)) + (carry U (k))) % 10 + ((U (k)) + (carry U (L - ((k) + 1)))) % 10 ∧
  (R U L (k)) = ((T U L (k)) + (carry (T U L) (k))) % 10 + ((T U L (k)) + (carry (T U L) (L - ((k) + 1)))) % 10 ∧
  9 = ((R U L (k)) + (carry (R U L) (k))) % 10 + ((R U L (k)) + (carry (R U L) (L - ((k) + 1)))) % 10)) ∧ (((A ((k + 1))) ≤ 18 ∧
  (P ((k + 1))) ≤ 18 ∧
  (U ((k + 1))) ≤ 18 ∧
  (T U L ((k + 1))) ≤ 18 ∧
  (R U L ((k + 1))) ≤ 18 ∧
  (carry A (((k + 1)) + 1)) ≤ 1 ∧
  (carry A (V - (((k + 1)) + 1))) ≤ 1 ∧
  (carry P (((k + 1)) + 1)) ≤ 1 ∧
  (carry P (W - (((k + 1)) + 1))) ≤ 1 ∧
  (carry U ((k + 1))) ≤ 1 ∧
  (carry (T U L) ((k + 1))) ≤ 1 ∧
  (carry (R U L) ((k + 1))) ≤ 1 ∧
  (carry U (L - (((k + 1)) + 1))) ≤ 1 ∧
  (carry (T U L) (L - (((k + 1)) + 1))) ≤ 1 ∧
  (carry (R U L) (L - (((k + 1)) + 1))) ≤ 1)) ∧
        (((carry A ((k + 1) + 1)) = ((A (k + 1)) + (carry A ((k) + 1))) / 10 ∧
  (carry A (V - ((k) + 1))) = ((A (k + 1)) + (carry A (V - ((k + 1) + 1)))) / 10 ∧
  (P (k + 1)) = ((A (k + 1)) + (carry A ((k) + 1))) % 10 + ((A (k)) + (carry A (V - ((k) + 1)))) % 10 ∧
  (carry P ((k + 1) + 1)) = ((P (k + 1)) + (carry P ((k) + 1))) / 10 ∧
  (carry P (W - ((k) + 1))) = ((P (k + 1)) + (carry P (W - ((k + 1) + 1)))) / 10 ∧
  (U (k + 1)) = ((P (k + 1)) + (carry P ((k) + 1))) % 10 + ((P (k)) + (carry P (W - ((k) + 1)))) % 10 ∧
  (carry U (k + 1)) = ((U (k)) + (carry U (k))) / 10 ∧
  (carry (T U L) (k + 1)) = ((T U L (k)) + (carry (T U L) (k))) / 10 ∧
  (carry (R U L) (k + 1)) = ((R U L (k)) + (carry (R U L) (k))) / 10 ∧
  (carry U (L - ((k) + 1))) = ((U (k + 1)) + (carry U (L - ((k + 1) + 1)))) / 10 ∧
  (carry (T U L) (L - ((k) + 1))) = ((T U L (k + 1)) + (carry (T U L) (L - ((k + 1) + 1)))) / 10 ∧
  (carry (R U L) (L - ((k) + 1))) = ((R U L (k + 1)) + (carry (R U L) (L - ((k + 1) + 1)))) / 10 ∧
  (T U L (k + 1)) = ((U (k + 1)) + (carry U (k + 1))) % 10 + ((U (k + 1)) + (carry U (L - ((k + 1) + 1)))) % 10 ∧
  (R U L (k + 1)) = ((T U L (k + 1)) + (carry (T U L) (k + 1))) % 10 + ((T U L (k + 1)) + (carry (T U L) (L - ((k + 1) + 1)))) % 10 ∧
  (Q U L (k + 1)) = ((R U L (k + 1)) + (carry (R U L) (k + 1))) % 10 + ((R U L (k + 1)) + (carry (R U L) (L - ((k + 1) + 1)))) % 10))) := same_actual_first_exit_has_machine_trace A P U V W L i hA hP hU hT hR hWV hLW hQ hB hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hi hFrame

#print axioms same_actual_first_exit_has_machine_trace

