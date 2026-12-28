import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
A nongrowing output-nine column has exactly three necessary coefficient
phases, with opposite incoming carries. The carries are those of the
same admissible word, not independent choices or realization witnesses.
-/
namespace P196.Direct196Nongrowth.NongrowingOutputNineInverse

open DecimalDigits FoldedDecimal DecimalZeroGap
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem reflected_index (L i : Nat) :
    L-1-i=L-(i+1) := by
  omega

private theorem nine_inverse_scalar (x l r a b : Nat)
    (hx : x≤18) (hl : l≤1) (hr : r≤1)
    (ha : a=(x+l)/10) (hb : b=(x+r)/10)
    (he : 9+10*(a+b)=2*x+l+r) :
    l+r=1 ∧
      ((x=4 ∧ a=0 ∧ b=0) ∨
       (x=9 ∧ a=l ∧ b=r) ∨
       (x=14 ∧ a=1 ∧ b=1)) := by
  omega

theorem nongrowing_output_nine_inverse
    (q : Nat→Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i<L)
    (hZero : carry q L=0)
    (hTarget : nextColumns q L i=9) :
    carry q i+backCarry q L (i+1)=1 ∧
      ((q i=4 ∧ carry q (i+1)=0 ∧ backCarry q L i=0) ∨
       (q i=9 ∧ carry q (i+1)=carry q i ∧
         backCarry q L i=backCarry q L (i+1)) ∨
       (q i=14 ∧ carry q (i+1)=1 ∧ backCarry q L i=1)) := by
  have hMirror := reflected_index L i
  have hTransition :=
    folded_carry_transition q L i hi hq.2.2.2.1
  have hBack : backCarry q L i=(q i+backCarry q L (i+1))/10 := by
    simpa only [backCarry,hMirror] using hTransition.2
  have hEmission := next_column_no_overflow q L i hi hq.2.2.2.1 hZero
  have hEquation :
      9+10*(carry q (i+1)+backCarry q L i)=
        2*q i+carry q i+backCarry q L (i+1) := by
    simpa only [hTarget,backCarry,hMirror] using hEmission
  exact nine_inverse_scalar (q i) (carry q i)
    (backCarry q L (i+1)) (carry q (i+1)) (backCarry q L i)
    (hq.2.2.1 i hi)
    (carry_bounded q L hq.2.2.1 i (Nat.le_of_lt hi))
    (backCarry_bounded q L (i+1) hq.2.2.1)
    hTransition.1 hBack hEquation

#print axioms nongrowing_output_nine_inverse
end P196.Direct196Nongrowth.NongrowingOutputNineInverse
