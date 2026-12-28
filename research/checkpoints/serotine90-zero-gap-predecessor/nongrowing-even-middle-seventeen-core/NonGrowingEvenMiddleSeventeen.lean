import P196.Direct196Nongrowth.Foundation

/-!
SOURCE_ONLY_UNCOMPILED.
The middle output17 of an even-width nongrowing admissible row has two
exact predecessor coefficient/carry phases. The interface permits j=0.
This is a local backward restriction, not an original196 occurrence claim.
-/
namespace P196.Direct196Nongrowth.NonGrowingEvenMiddleSeventeen

open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem middle_indices (N j : Nat) (hWidth : N=2*j+2) :
    j<N ∧ N-j=j+2 ∧ N-1-j=j+1 := by
  omega

private theorem middle_seventeen_scalar (x c0 c1 c2 : Nat)
    (hx : x≤18) (hc0 : c0≤1)
    (h1 : c1=(x+c0)/10) (h2 : c2=(x+c1)/10)
    (he : 17+10*(c1+c2)=2*x+c0+c1) :
    (x=8 ∧ c0=1 ∧ c1=0 ∧ c2=0) ∨
    (x=18 ∧ c0=0 ∧ c1=1 ∧ c2=1) := by
  omega

theorem nongrowing_even_middle_seventeen
    (q : Nat→Nat) (N j : Nat)
    (hq : Admissible N q) (hWidth : N=2*j+2)
    (hZero : carry q N=0)
    (hTarget : nextColumns q N j=17) :
    (q j=8 ∧ carry q j=1 ∧ carry q (j+1)=0 ∧ carry q (j+2)=0) ∨
    (q j=18 ∧ carry q j=0 ∧ carry q (j+1)=1 ∧ carry q (j+2)=1) := by
  obtain ⟨hj,hHigh,hMirror⟩ := middle_indices N j hWidth
  have hSym : q (j+1)=q j := by
    have hs := hq.2.2.2.1 j hj
    rw [hMirror] at hs
    exact hs.symm
  have hC1 : carry q (j+1)=(q j+carry q j)/10 := rfl
  have hC2 : carry q (j+2)=(q j+carry q (j+1))/10 := by
    change (q (j+1)+carry q (j+1))/10=_
    rw [hSym]
  have he := next_column_no_overflow q N j hj hq.2.2.2.1 hZero
  rw [hTarget,hHigh,hMirror] at he
  exact middle_seventeen_scalar (q j) (carry q j)
    (carry q (j+1)) (carry q (j+2))
    (hq.2.2.1 j hj)
    (carry_bounded q N hq.2.2.1 j (Nat.le_of_lt hj))
    hC1 hC2 he

#print axioms nongrowing_even_middle_seventeen
end P196.Direct196Nongrowth.NonGrowingEvenMiddleSeventeen
