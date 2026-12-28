import EightSeventeenFourteenInterior

open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_same_growing_future_head_ne_fifteen
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q)
    (hB : Admissible (L+1) (nextColumns q L))
    (hg : carry q L=1)
    (hB0 : carry (nextColumns q L) (L+1)=0)
    (hC0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0) :
    q 0≠15 :=
  P196.Research.EightSeventeenFourteenInterior.same_growing_future_head_ne_fifteen q L hq hB hg hB0 hC0

#print axioms literal_same_growing_future_head_ne_fifteen

theorem literal_same_low111_width_extension
    (P U : Nat → Nat) (W L k : Nat)
    (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hLW : L=W+1) (hGrowP : carry P W=1)
    (hPU : ∀ j, j<W+1 → nextColumns P W j=U j)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hk : k<W)
    (ul : carry U (k+1)=1)
    (tl : carry (nextColumns U L) (k+1)=1)
    (rl : carry (nextColumns (nextColumns U L) L) (k+1)=1) :
    k+1<W :=
  P196.Research.EightSeventeenFourteenInterior.same_low111_width_extension P U W L k hP hU hT hR hQ hB hLW hGrowP hPU hP0 hcU hcT hcR hcQ hcB hcC hk ul tl rl

#print axioms literal_same_low111_width_extension

theorem literal_same_complete_phase_b_fourteen_interior
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U)
    (hT : Admissible L (nextColumns U L))
    (hR : Admissible L (nextColumns (nextColumns U L) L))
    (hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))
    (hB : Admissible (L+1)
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L))
    (hWV : W=V+1) (hLW : L=W+1)
    (hGrowA : carry A V=1) (hGrowP : carry P W=1)
    (hAP : ∀ k, k<V+1 → nextColumns A V k=P k)
    (hPU : ∀ k, k<W+1 → nextColumns P W k=U k)
    (hP0 : P 0=10)
    (hcU : carry U L=0)
    (hcT : carry (nextColumns U L) L=0)
    (hcR : carry (nextColumns (nextColumns U L) L) L=0)
    (hcQ : carry (nextColumns (nextColumns (nextColumns U L) L) L) L=1)
    (hcB : carry
      (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)=0)
    (hcC : carry
      (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1)=0)
    (hsmall : ∀ k, k<L+1 →
      nextColumns
        (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (L+1) k≤9)
    (hPhase : ((∃ base, base≤9 ∧ (A i=base+9*carry A (V-i) ∧ carry A (i+1)=carry A (V-i))) ∨
  (A i=9 ∧ carry A (i+1)=1 ∧ carry A (V-i)=0) ∨
  (A i=9 ∧ carry A (i+1)=0 ∧ carry A (V-i)=1)))
    (hBoundary : (i+1<W ∧
  ((P i=1 ∨ P i=10) ∨ (P i=8 ∨ P i=17)) ∧
  carry P (i+1)=P i/10 ∧ carry P (W-i)=P i/10 ∧
  carry U (i+1)=0 ∧
  carry (nextColumns U L) (i+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (i+1)=1 ∧
  carry U (L-(i+1))=1 ∧
  carry (nextColumns U L) (L-(i+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(i+1))=0))
    (hFuture : ((nextColumns (nextColumns (nextColumns U L) L) L) i=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) i=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (i+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (i+1)=0)) :
    ((((∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11)) ∧
    (∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)))) ∧
    (∃ j, i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10))))) ∧
    (∃ j, (i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2)))))))))) ∧
    (∃ j, ((i≤j ∧ j+1<V ∧ j+2<W ∧ U (j+1)≠9 ∧
      (∀ k, i≤k → k≤j →
        (k+1<W ∧
  ((P k=1 ∨ P k=10) ∨ (P k=8 ∨ P k=17)) ∧
  carry P (k+1)=P k/10 ∧ carry P (W-k)=P k/10 ∧
  carry U (k+1)=0 ∧
  carry (nextColumns U L) (k+1)=1 ∧
  carry (nextColumns (nextColumns U L) L) (k+1)=1 ∧
  carry U (L-(k+1))=1 ∧
  carry (nextColumns U L) (L-(k+1))=0 ∧
  carry (nextColumns (nextColumns U L) L) (L-(k+1))=0) ∧ ((∃ base, base≤9 ∧ (A k=base+9*carry A (V-k) ∧ carry A (k+1)=carry A (V-k))) ∨
  (A k=9 ∧ carry A (k+1)=1 ∧ carry A (V-k)=0) ∨
  (A k=9 ∧ carry A (k+1)=0 ∧ carry A (V-k)=1)) ∧
        ((nextColumns (nextColumns (nextColumns U L) L) L) k=9 ∧ carry (nextColumns (nextColumns (nextColumns U L) L) L) k=1 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (k+1)=0 ∧
  carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (k+1)=0) ∧
        carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(k+1))=
          carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(i+1))) ∧
      (∀ k, i<k → k≤j → (U k=9 ∧ nextColumns U L k=9 ∧
  nextColumns (nextColumns U L) L k=9 ∧
  nextColumns (nextColumns (nextColumns U L) L) L k=9)) ∧
      (∀ k, i≤k → k<j → ((((P k)=1 ∨ (P k)=10) ∧ ((P (k+1))=8 ∨ (P (k+1))=17)) ∨
  (((P k)=8 ∨ (P k)=17) ∧ ((P (k+1))=1 ∨ (P (k+1))=10)))) ∧
      ((∃ base, base≤9 ∧ (A (j+1)=base+9*carry A (V-(j+1)) ∧ carry A ((j+1)+1)=carry A (V-(j+1)))) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=1 ∧ carry A (V-(j+1))=0) ∨
  (A (j+1)=9 ∧ carry A ((j+1)+1)=0 ∧ carry A (V-(j+1))=1)) ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠3 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠8 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠12 ∧
      nextColumns (nextColumns (nextColumns U L) L) L (j+1)≠17 ∧
      ((P j=1 ∨ P j=10) → U (j+1)=10 ∨ U (j+1)=11) ∧
      ((P j=8 ∨ P j=17) →
      (j+2<W ∧
    (U (j+1)=10 ∨ U (j+1)=11 ∨ U (j+1)=12 ∨ U (j+1)=14) ∧
    ((P (j+1)+8=U (j+1) ∧ carry P (W-(j+1))=0 ∧ carry P (j+2)=0) ∨
     (P (j+1)=U (j+1)+1 ∧ carry P (W-(j+1))=1 ∧ carry P (j+2)=1)) ∧
    carry U (L-(j+2))≤1 ∧
    carry (nextColumns U L) (L-(j+2))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+2))≤1 ∧
    (((U (j+1))=10 ∧ (nextColumns U L (j+1))=(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=1+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=3+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=11 ∧ (nextColumns U L (j+1))=2+(carry U (L-(j+2))) ∧ (nextColumns (nextColumns U L) L (j+1))=5+2*(carry U (L-(j+2)))+(carry (nextColumns U L) (L-(j+2))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=11+4*(carry U (L-(j+2)))+2*(carry (nextColumns U L) (L-(j+2)))+(carry (nextColumns (nextColumns U L) L) (L-(j+2)))) ∨
  ((U (j+1))=12 ∧ (nextColumns U L (j+1))=4 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=0 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0) ∨
  ((U (j+1))=14 ∧ (nextColumns U L (j+1))=9 ∧ (nextColumns (nextColumns U L) L (j+1))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+1))=9 ∧ (carry U (L-(j+2)))=1 ∧ (carry (nextColumns U L) (L-(j+2)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+2)))=0)) ∧
    carry U (j+2)=1 ∧
    carry (nextColumns U L) (j+2)=(nextColumns U L (j+1)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+2)=
      (nextColumns (nextColumns U L) L (j+1)+1)/10)) ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=1 ∧
    (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠3 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠8 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠12 ∧ (nextColumns (nextColumns (nextColumns U L) L) L) (j+1)≠17 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L) (j+1)=9 →
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (j+2)=1 ∧
      carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+2))=carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1)) ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (j+2)=0 ∧
      carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) (j+2)=0 ∧
      ((carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=9 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=9 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2))=1 ∧
        carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1)) ((L+1)-(j+2))=1) ∨
       (carry (nextColumns (nextColumns (nextColumns U L) L) L) (L-(j+1))=1 ∧
        nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L (j+1)=0 ∧
        nextColumns (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) (L+1) (j+1)=
          carry (nextColumns (nextColumns (nextColumns (nextColumns U L) L) L) L) ((L+1)-(j+2)))))) ∧
      ((P j=8 ∨ P j=17) →
        (∃ base, (base=2 ∨ base=3 ∨ base=4 ∨ base=6) ∧
      U (j+1)=base+8 ∧ (P (j+1) = base + 9 * carry P (W - (j+1)) ∧
  carry P ((j+1) + 1) = carry P (W - (j+1))) ∧
      ((((P ((j+1) + 1)) + base = (U ((j+1) + 1)) + 9 * (carry P (W - ((j+1) + 1))) ∧ (carry P ((j+1) + 2)) = (carry P (W - ((j+1) + 1)))) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 1 ∧ (carry P (W - ((j+1) + 1))) = 0 ∧ (carry P (W - ((j+1) + 2))) = 0 ∧ (carry P ((j+1) + 2)) = 1 ∧ (U ((j+1) + 1)) + 1 = base) ∨
  ((P ((j+1) + 1)) = 9 ∧ (carry P (W - (j+1))) = 0 ∧ (carry P (W - ((j+1) + 1))) = 1 ∧ (carry P (W - ((j+1) + 2))) = 1 ∧ (carry P ((j+1) + 2)) = 0 ∧ (U ((j+1) + 1)) = base + 10)) ∧
    ((∃ nextBase, nextBase ≤ 9 ∧ (P ((j+1) + 1) = nextBase + 9 * carry P (W - ((j+1) + 1)) ∧
  carry P (((j+1) + 1) + 1) = carry P (W - ((j+1) + 1))) ∧ U ((j+1) + 1) = base + nextBase) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 1 ∧ carry P (W - ((j+1) + 1)) = 0) ∧ U ((j+1) + 1) + 1 = base) ∨
     ((P ((j+1) + 1) = 9 ∧ carry P (((j+1) + 1) + 1) = 0 ∧ carry P (W - ((j+1) + 1)) = 1) ∧ U ((j+1) + 1) = base + 10))) ∧
      U ((j+1)+1)≤base+10)))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 →
        ((nextColumns (nextColumns (nextColumns U L) L) L (j+1)=9 ∧
    j+3<W ∧
    (((U (j+2))=9 ∧ (nextColumns U L (j+2))=0 ∧ (nextColumns (nextColumns U L) L (j+2))=1+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=3+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=1) ∨
  ((U (j+2))=10 ∧ (nextColumns U L (j+2))=1+(carry U (L-(j+3))) ∧ (nextColumns (nextColumns U L) L (j+2))=3+2*(carry U (L-(j+3)))+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=7+4*(carry U (L-(j+3)))+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3)))) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=3 ∧ (nextColumns (nextColumns U L) L (j+2))=7+(carry (nextColumns U L) (L-(j+3))) ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=15+2*(carry (nextColumns U L) (L-(j+3)))+(carry (nextColumns (nextColumns U L) L) (L-(j+3))) ∧ (carry U (L-(j+3)))=0) ∨
  ((U (j+2))=11 ∧ (nextColumns U L (j+2))=4 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=1 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0) ∨
  ((U (j+2))=14 ∧ (nextColumns U L (j+2))=9 ∧ (nextColumns (nextColumns U L) L (j+2))=9 ∧ (nextColumns (nextColumns (nextColumns U L) L) L (j+2))=9 ∧ (carry U (L-(j+3)))=0 ∧ (carry (nextColumns U L) (L-(j+3)))=0 ∧ (carry (nextColumns (nextColumns U L) L) (L-(j+3)))=0)) ∧
    (∃ base, (base=3 ∨ base=4 ∨ base=5 ∨ base=8) ∧
      (P (j+2) = base + 9 * carry P (W - (j+2)) ∧
  carry P ((j+2) + 1) = carry P (W - (j+2))) ∧ U (j+2)=6+base) ∧
    carry U (L-(j+3))≤1 ∧
    carry (nextColumns U L) (L-(j+3))≤1 ∧
    carry (nextColumns (nextColumns U L) L) (L-(j+3))≤1 ∧
    carry U (j+3)=1 ∧
    carry (nextColumns U L) (j+3)=(nextColumns U L (j+2)+1)/10 ∧
    carry (nextColumns (nextColumns U L) L) (j+3)=
      (nextColumns (nextColumns U L) L (j+2)+1)/10 ∧
    (U (j+2)=14 → ((j+2)+1<W ∧ U ((j+2)+1)=9 ∧
    nextColumns U L ((j+2)+1)=9 ∧
    nextColumns (nextColumns U L) L ((j+2)+1)=9 ∧
    nextColumns (nextColumns (nextColumns U L) L) L ((j+2)+1)=9 ∧
    (P ((j+2)+1) = 1 + 9 * carry P (W - ((j+2)+1)) ∧
  carry P (((j+2)+1) + 1) = carry P (W - ((j+2)+1))) ∧
    carry U ((j+2)+2)=1 ∧ carry (nextColumns U L) ((j+2)+2)=1 ∧
    carry (nextColumns (nextColumns U L) L) ((j+2)+2)=1 ∧
    carry U (L-((j+2)+2))=0 ∧ carry (nextColumns U L) (L-((j+2)+2))=0 ∧
    carry (nextColumns (nextColumns U L) L) (L-((j+2)+2))=0 ∧
    ((j+2)+2<W ∨ W=(j+2)+2) ∧
    (W=(j+2)+2 → P ((j+2)+1)=10)))) ∧
        (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=1 ∧
    ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠3 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠8 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠12 ∧ ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)≠17 ∧
    (((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+1)=9 →
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) ((j+1)+2)=1 ∧
      carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+2))=carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1)) ∧
      carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((j+1)+2)=0 ∧
      carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((j+1)+2)=0 ∧
      ((carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=0 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=9 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=9 ∧
        carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))=1 ∧
        carry (nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1)) ((L+1)-((j+1)+2))=1) ∨
       (carry ((nextColumns (nextColumns (nextColumns U L) L) L)) (L-((j+1)+1))=1 ∧
        nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L ((j+1)+1)=0 ∧
        nextColumns (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) (L+1) ((j+1)+1)=
          carry (nextColumns ((nextColumns (nextColumns (nextColumns U L) L) L)) L) ((L+1)-((j+1)+2))))))))) ∧
      ((P j=8 ∨ P j=17) → U (j+1)=14 → U (j+2)=14 → j+4<W)) :=
  P196.Research.EightSeventeenFourteenInterior.same_complete_phase_b_fourteen_interior A P U V W L i hA hP hU hT hR hQ hB hWV hLW hGrowA hGrowP hAP hPU hP0 hcU hcT hcR hcQ hcB hcC hsmall hPhase hBoundary hFuture

#print axioms literal_same_complete_phase_b_fourteen_interior
