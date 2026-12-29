import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
A bounded SAME-row center transport for the retained K/L ancestry.
For an even width R=2*j-2, the two middle input coefficients coincide.
The ordinary carry recurrence therefore has stabilized after the left
middle coefficient. Combining this fact with the existing nongrowing
emission yields the exact coupled center equation below.

In the original K/L branch, j>=15, both rows are admissible, the terminal
carry is zero and the full bounded SAME map is already supplied. Hence
all premises below are inherited. The conclusion does not fix either
carry to zero/one and does not select a central coefficient.
No CommonFrame definition, prefix classifier, rank or inverse is used.
-/
namespace P196.Direct196Nongrowth.EvenMiddleNongrowingTransport

open DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false

private theorem middle_indices (R j : Nat)
    (hj : 2 ≤ j) (hWidth : R = 2*j-2) :
    j-2 < R ∧ j ≤ R ∧ (j-2)+1=j-1 ∧ (j-1)+1=j ∧
      R-1-(j-2)=j-1 ∧ R-(j-2)=j := by
  omega

private theorem repeated_middle_carry (x a b c : Nat)
    (hx : x ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1)
    (hFirst : b = (x+a)/10) (hSecond : c = (x+b)/10) :
    c=b := by
  by_cases hSmall : x ≤ 8
  · omega
  · by_cases hNine : x=9
    · omega
    · omega

private theorem middle_affine (v x a c : Nat)
    (h : v+10*(c+c)=2*x+a+c) : v+19*c=2*x+a := by
  omega

theorem same_even_middle_nongrowing_transfer
    (q r : Nat → Nat) (R j : Nat)
    (hq : Admissible R q) (hj : 2 ≤ j)
    (hWidth : R=2*j-2) (hZero : carry q R=0)
    (hMap : ∀ i, i<R → nextColumns q R i=r i) :
    carry q j=carry q (j-1) ∧
      r (j-2)+19*carry q (j-1)=2*q (j-2)+carry q (j-2) := by
  obtain ⟨hi,hjR,hNext,hRight,hMirror,hReflect⟩ :=
    middle_indices R j hj hWidth
  have hPair : q (j-1)=q (j-2) := by
    have hSym := hq.2.2.2.1 (j-2) hi
    simpa only [hMirror] using hSym.symm
  have hFirst :
      carry q (j-1)=(q (j-2)+carry q (j-2))/10 := by
    have h := (folded_carry_transition q R (j-2) hi hq.2.2.2.1).1
    simpa only [hNext] using h
  have hSecond :
      carry q j=(q (j-2)+carry q (j-1))/10 := by
    have h : carry q ((j-1)+1)=(q (j-1)+carry q (j-1))/10 := rfl
    simpa only [hRight,hPair] using h
  have hSame : carry q j=carry q (j-1) :=
    repeated_middle_carry
      (q (j-2)) (carry q (j-2)) (carry q (j-1)) (carry q j)
      (hq.2.2.1 (j-2) hi)
      (carry_bounded q R hq.2.2.1 (j-2) (Nat.le_of_lt hi))
      (carry_bounded q R hq.2.2.1 (j-1)
        (Nat.le_trans (Nat.sub_le j 1) hjR))
      hFirst hSecond
  have hEmission := next_column_no_overflow q R (j-2) hi hq.2.2.2.1 hZero
  rw [hNext,hReflect,hMirror,hSame,hMap (j-2) hi] at hEmission
  exact ⟨hSame,middle_affine
    (r (j-2)) (q (j-2)) (carry q (j-2)) (carry q (j-1)) hEmission⟩

#print axioms same_even_middle_nongrowing_transfer
end P196.Direct196Nongrowth.EvenMiddleNongrowingTransport
