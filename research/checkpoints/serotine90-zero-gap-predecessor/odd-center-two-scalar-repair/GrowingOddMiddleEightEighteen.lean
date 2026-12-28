import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
Necessary center profiles for an odd-width growing admissible row whose
SAME next column at the center is eight or eighteen. The current center
is even. Five affine families retain every target-eight carry phase;
target eighteen has two correlated alternatives. Unspecified preceding
carry bits remain free under their explicit bound.

The four reflected-carry identities are literal consequences of N=2*j+1.
The j=1 / N=3 terminal-carry boundary is retained. This generic endpoint
does not assume an actual orbit occurrence, a prefix, or a child carry
phase; it can be applied to the actual SAME map without adding a caller
hypothesis. No inverse expansion or finite-search certificate is used.
-/
namespace P196.Direct196Nongrowth.GrowingOddMiddleEightEighteen

open DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem odd_middle_indices (N j : Nat)
    (hN : N=2*j+1) (hj : 1≤j) :
    0<j ∧ j<N ∧ j-1<N ∧ j+1<N ∧
    N-1-j=j ∧ N-1-(j+1)=j-1 ∧
    N-j=j+1 ∧ N-j+1=j+2 ∧
    N-(j-1)=j+2 ∧ N-(j+1)=j ∧ N-(j+2)=j-1 ∧
    j-1+1=j := by
  omega

private theorem odd_middle_eight_scalar (z x p c0 c1 c2 : Nat)
    (hz : z≤18) (hx : x≤18) (hp : p≤1)
    (hEven : x%2=0)
    (h0 : c0=(z+p)/10)
    (h1 : c1=(x+c0)/10)
    (h2 : c2=(z+c1)/10)
    (he : 8+10*(c1+c2)=x+z+c0+c1) :
    (x≤8 ∧ z+x=8 ∧ c0=0 ∧ c1=0 ∧ c2=0) ∨
    (10≤x ∧ x≤16 ∧ z+x=17 ∧ c0=0 ∧ c1=1 ∧ c2=0) ∨
    (z=9 ∧ x=18 ∧ p=0 ∧ c0=0 ∧ c1=1 ∧ c2=1) ∨
    (x≤6 ∧ z+x=17 ∧ c0=1 ∧ c1=0 ∧ c2=1) ∨
    (10≤x ∧ x≤16 ∧ z+x=26 ∧ c0=1 ∧ c1=1 ∧ c2=1) := by
  have hc0 : c0 ≤ 1 := by omega
  have hc1 : c1 ≤ 1 := by omega
  have hc2 : c2 ≤ 1 := by omega
  have hc0Cases : c0 = 0 ∨ c0 = 1 := by omega
  have hc1Cases : c1 = 0 ∨ c1 = 1 := by omega
  have hc2Cases : c2 = 0 ∨ c2 = 1 := by omega
  rcases hc0Cases with rfl | rfl <;>
    rcases hc1Cases with rfl | rfl <;>
    rcases hc2Cases with rfl | rfl <;>
    omega


private theorem odd_middle_eighteen_scalar (z x p c0 c1 c2 : Nat)
    (hz : z≤18) (hx : x≤18) (hp : p≤1)
    (hEven : x%2=0)
    (h0 : c0=(z+p)/10)
    (h1 : c1=(x+c0)/10)
    (h2 : c2=(z+c1)/10)
    (he : 18+10*(c1+c2)=x+z+c0+c1) :
    (z=9 ∧ x=8 ∧ p=1 ∧ c0=1 ∧ c1=0 ∧ c2=0) ∨
    (z=18 ∧ x=18 ∧ c0=1 ∧ c1=1 ∧ c2=1) := by
  have hc0 : c0 ≤ 1 := by omega
  have hc1 : c1 ≤ 1 := by omega
  have hc2 : c2 ≤ 1 := by omega
  have hc0Cases : c0 = 0 ∨ c0 = 1 := by omega
  have hc1Cases : c1 = 0 ∨ c1 = 1 := by omega
  have hc2Cases : c2 = 0 ∨ c2 = 1 := by omega
  rcases hc0Cases with rfl | rfl <;>
    rcases hc1Cases with rfl | rfl <;>
    rcases hc2Cases with rfl | rfl <;>
    omega


private theorem odd_middle_data
    (q : Nat→Nat) (N j : Nat)
    (hq : Admissible N q) (hN : N=2*j+1)
    (hj : 1≤j) (hGrow : carry q N=1) :
    q (j-1)≤18 ∧ q j≤18 ∧ carry q (j-1)≤1 ∧ q j%2=0 ∧
    q (j+1)=q (j-1) ∧
    backCarry q N (j-1)=carry q (j+2) ∧
    backCarry q N j=carry q (j+1) ∧
    backCarry q N (j+1)=carry q j ∧
    backCarry q N (j+2)=carry q (j-1) ∧
    carry q j=(q (j-1)+carry q (j-1))/10 ∧
    carry q (j+1)=(q j+carry q j)/10 ∧
    carry q (j+2)=(q (j-1)+carry q (j+1))/10 ∧
    nextColumns q N j+10*(carry q (j+1)+carry q (j+2))=
      q j+q (j-1)+carry q j+carry q (j+1) := by
  obtain ⟨hj0,hjN,hPrevN,hNextN,hCenter,hMirrorNext,
    hReflect,hReflectNext,hBackPrev,hBackNext,hBackSecond,hPrevSucc⟩ :=
      odd_middle_indices N j hN hj
  have hEven : q j%2=0 := hq.2.2.2.2 j hjN hCenter.symm
  have hNext : q (j+1)=q (j-1) := by
    simpa only [hMirrorNext] using hq.2.2.2.1 (j+1) hNextN
  have hp : carry q (j-1)≤1 :=
    carry_bounded q N hq.2.2.1 (j-1) (Nat.le_of_lt hPrevN)
  have h0 : carry q j=(q (j-1)+carry q (j-1))/10 := by
    simpa only [hPrevSucc] using
      (folded_carry_transition q N (j-1) hPrevN hq.2.2.2.1).1
  have h1 : carry q (j+1)=(q j+carry q j)/10 :=
    (folded_carry_transition q N j hjN hq.2.2.2.1).1
  have h2 : carry q (j+2)=(q (j-1)+carry q (j+1))/10 := by
    have he := (folded_carry_transition q N (j+1) hNextN hq.2.2.2.1).1
    change carry q (j+2)=(q (j+1)+carry q (j+1))/10 at he
    simpa only [hNext] using he
  have hBalance := next_column_overflow_interior q N j
    hj0 hjN hq.2.2.2.1 hGrow
  rw [hReflectNext,hReflect] at hBalance
  have hBP : backCarry q N (j-1)=carry q (j+2) := by
    simp only [backCarry,hBackPrev]
  have hB0 : backCarry q N j=carry q (j+1) := by
    simp only [backCarry,hReflect]
  have hB1 : backCarry q N (j+1)=carry q j := by
    simp only [backCarry,hBackNext]
  have hB2 : backCarry q N (j+2)=carry q (j-1) := by
    simp only [backCarry,hBackSecond]
  exact ⟨hq.2.2.1 (j-1) hPrevN,hq.2.2.1 j hjN,hp,hEven,hNext,
    hBP,hB0,hB1,hB2,h0,h1,h2,hBalance⟩

theorem growing_odd_middle_eight_eighteen
    (q : Nat→Nat) (N j : Nat)
    (hq : Admissible N q) (hN : N=2*j+1)
    (hj : 1≤j) (hGrow : carry q N=1)
    (hTarget : nextColumns q N j=8 ∨ nextColumns q N j=18) :
    carry q (j-1)≤1 ∧ q j%2=0 ∧ q (j+1)=q (j-1) ∧
    backCarry q N (j-1)=carry q (j+2) ∧
    backCarry q N j=carry q (j+1) ∧
    backCarry q N (j+1)=carry q j ∧
    backCarry q N (j+2)=carry q (j-1) ∧
    ((nextColumns q N j=8 ∧
       ((q j≤8 ∧ q (j-1)+q j=8 ∧
          carry q j=0 ∧ carry q (j+1)=0 ∧ carry q (j+2)=0) ∨
        (10≤q j ∧ q j≤16 ∧ q (j-1)+q j=17 ∧
          carry q j=0 ∧ carry q (j+1)=1 ∧ carry q (j+2)=0) ∨
        (q (j-1)=9 ∧ q j=18 ∧ carry q (j-1)=0 ∧
          carry q j=0 ∧ carry q (j+1)=1 ∧ carry q (j+2)=1) ∨
        (q j≤6 ∧ q (j-1)+q j=17 ∧
          carry q j=1 ∧ carry q (j+1)=0 ∧ carry q (j+2)=1) ∨
        (10≤q j ∧ q j≤16 ∧ q (j-1)+q j=26 ∧
          carry q j=1 ∧ carry q (j+1)=1 ∧ carry q (j+2)=1))) ∨
     (nextColumns q N j=18 ∧
       ((q (j-1)=9 ∧ q j=8 ∧ carry q (j-1)=1 ∧
          carry q j=1 ∧ carry q (j+1)=0 ∧ carry q (j+2)=0) ∨
        (q (j-1)=18 ∧ q j=18 ∧
          carry q j=1 ∧ carry q (j+1)=1 ∧ carry q (j+2)=1)))) := by
  obtain ⟨hz,hx,hp,hEven,hNext,hBP,hB0,hB1,hB2,h0,h1,h2,hBalance⟩ :=
    odd_middle_data q N j hq hN hj hGrow
  refine ⟨hp,hEven,hNext,hBP,hB0,hB1,hB2,?_⟩
  rcases hTarget with hEight | hEighteen
  · refine Or.inl ⟨hEight,?_⟩
    exact odd_middle_eight_scalar
      (q (j-1)) (q j) (carry q (j-1))
      (carry q j) (carry q (j+1)) (carry q (j+2))
      hz hx hp hEven h0 h1 h2 (by simpa only [hEight] using hBalance)
  · refine Or.inr ⟨hEighteen,?_⟩
    exact odd_middle_eighteen_scalar
      (q (j-1)) (q j) (carry q (j-1))
      (carry q j) (carry q (j+1)) (carry q (j+2))
      hz hx hp hEven h0 h1 h2 (by simpa only [hEighteen] using hBalance)

#print axioms growing_odd_middle_eight_eighteen
end P196.Direct196Nongrowth.GrowingOddMiddleEightEighteen
