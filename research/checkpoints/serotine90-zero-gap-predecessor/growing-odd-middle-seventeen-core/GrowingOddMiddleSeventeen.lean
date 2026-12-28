import P196.Direct196Nongrowth.Foundation

/-!
SOURCE_ONLY_UNCOMPILED.
Necessary local middle profiles for a growing odd-width admissible row.
The actual current-center parity and exact forward carry recurrences are
retained. The predecessor carry is fixed only in the first alternative;
in the other three alternatives it remains free under the common bound.
No occurrence, orbit exclusion or finite-word realization is asserted.
-/
namespace P196.Direct196Nongrowth.GrowingOddMiddleSeventeen

open DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem odd_middle_indices (N j : Nat)
    (hN : N=2*j+1) (hj : 1≤j) :
    0<j ∧ j<N ∧ j-1<N ∧ j+1<N ∧
    N-1-j=j ∧ N-1-(j+1)=j-1 ∧
    N-j=j+1 ∧ N-j+1=j+2 ∧ j-1+1=j := by
  omega

private theorem odd_middle_seventeen_scalar (z x p c0 c1 c2 : Nat)
    (hz : z≤18) (hx : x≤18) (hp : p≤1)
    (hEven : x%2=0)
    (h0 : c0=(z+p)/10)
    (h1 : c1=(x+c0)/10)
    (h2 : c2=(z+c1)/10)
    (he : 17+10*(c1+c2)=x+z+c0+c1) :
    (z=9 ∧ x=8 ∧ p=0 ∧ c0=0 ∧ c1=0 ∧ c2=0) ∨
    (z=18 ∧ x=8 ∧ c0=1 ∧ c1=0 ∧ c2=1) ∨
    (z=8 ∧ x=18 ∧ c0=0 ∧ c1=1 ∧ c2=0) ∨
    (z=17 ∧ x=18 ∧ c0=1 ∧ c1=1 ∧ c2=1) := by
  omega

theorem growing_odd_middle_seventeen
    (q : Nat→Nat) (N j : Nat)
    (hq : Admissible N q) (hN : N=2*j+1)
    (hj : 1≤j) (hGrow : carry q N=1)
    (hTarget : nextColumns q N j=17) :
    carry q (j-1)≤1 ∧
      ((q (j-1)=9 ∧ q j=8 ∧ carry q (j-1)=0 ∧
        carry q j=0 ∧ carry q (j+1)=0 ∧ carry q (j+2)=0) ∨
       (q (j-1)=18 ∧ q j=8 ∧
        carry q j=1 ∧ carry q (j+1)=0 ∧ carry q (j+2)=1) ∨
       (q (j-1)=8 ∧ q j=18 ∧
        carry q j=0 ∧ carry q (j+1)=1 ∧ carry q (j+2)=0) ∨
       (q (j-1)=17 ∧ q j=18 ∧
        carry q j=1 ∧ carry q (j+1)=1 ∧ carry q (j+2)=1)) := by
  obtain ⟨hj0,hjN,hPrevN,hNextN,hCenter,hMirrorNext,
    hReflect,hReflectNext,hPrevSucc⟩ := odd_middle_indices N j hN hj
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
  rw [hTarget,hReflectNext,hReflect] at hBalance
  exact ⟨hp,odd_middle_seventeen_scalar
    (q (j-1)) (q j) (carry q (j-1))
    (carry q j) (carry q (j+1)) (carry q (j+2))
    (hq.2.2.1 (j-1) hPrevN) (hq.2.2.1 j hjN)
    hp hEven h0 h1 h2 hBalance⟩

#print axioms growing_odd_middle_seventeen
end P196.Direct196Nongrowth.GrowingOddMiddleSeventeen
