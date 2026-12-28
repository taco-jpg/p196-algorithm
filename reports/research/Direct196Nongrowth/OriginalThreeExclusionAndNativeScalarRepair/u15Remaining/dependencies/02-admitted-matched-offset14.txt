import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED.
Generic-index transport of the exact accepted incoming_a_base helper.
No recurrence, actual196 occurrence or new native acceptance is asserted.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap
namespace P196.Direct196Nongrowth.GrowingMatchedOffset

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

private theorem incoming_a_base (a alpha delta back lowNext c : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hDelta : delta≤1)
    (hC0 : 1≤c) (hC8 : c≤8)
    (hBack : back=(a+delta)/10) (hLow : lowNext=(a+alpha)/10)
    (hBalance : a+back=c+10*lowNext) :
    a=c+9*back ∧ lowNext=back := by
  by_cases hSmall : a≤8
  · have hBDiv : (a+delta)/10=0 := Nat.div_eq_of_lt (by omega)
    have hLDiv : (a+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hBDiv] at hBack
    rw [hLDiv] at hLow
    omega
  · by_cases hNine : a=9
    · have hBackBound : back≤1 := by omega
      have hLowBound : lowNext≤1 := by omega
      omega
    · have hBDiv : (a+delta)/10=1 := by
        clear hBalance
        omega
      have hLDiv : (a+alpha)/10=1 := by
        clear hBalance
        omega
      rw [hBDiv] at hBack
      rw [hLDiv] at hLow
      omega

theorem physical_matched_growing_offset
    (q : Nat → Nat) (L i base c h : Nat)
    (hq : Admissible L q)
    (hRoom : 0<i ∧ i<L)
    (hGrow : carry q L=1)
    (hPrevious : q (i-1)=base+9*h)
    (hLow : carry q i=h)
    (hBackPrevious : backCarry q L (i-1)=h)
    (hNext : nextColumns q L i=base+c)
    (hOffset : 1≤c ∧ c≤8) :
    q i=c+9*backCarry q L i ∧
    carry q (i+1)=backCarry q L i := by
  have hGrowth := growth_identity q L i hq hGrow hRoom.1 hRoom.2
  change nextColumns q L i+10*backCarry q L (i-1)=
    output q i+q (i-1)+backCarry q L i at hGrowth
  rw [hNext,hPrevious,hBackPrevious] at hGrowth
  have hColumn := column_equation q i
  rw [hLow] at hColumn
  have hBalance : q i+backCarry q L i=c+10*carry q (i+1) := by omega
  have hBack := back_equation q L i hq hRoom.2
  change backCarry q L i=(q i+backCarry q L (i+1))/10 at hBack
  have hLowRec : carry q (i+1)=(q i+carry q i)/10 := rfl
  have hLowBit : carry q i≤1 :=
    carry_bounded q L hq.2.2.1 i (Nat.le_of_lt hRoom.2)
  have hInnerBit : backCarry q L (i+1)≤1 :=
    carry_bounded q L hq.2.2.1 (L-(i+1)) (Nat.sub_le _ _)
  exact incoming_a_base (q i) (carry q i) (backCarry q L (i+1))
    (backCarry q L i) (carry q (i+1)) c
    (hq.2.2.1 i hRoom.2) hLowBit hInnerBit hOffset.1 hOffset.2
    hBack hLowRec hBalance

#print axioms physical_matched_growing_offset
end P196.Direct196Nongrowth.GrowingMatchedOffset
