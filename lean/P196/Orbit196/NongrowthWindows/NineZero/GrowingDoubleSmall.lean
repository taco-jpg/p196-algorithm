import P196.Foundations.LychrelDigitSums

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.GrowingNineZeroDoubleSmall

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open Direct196Nongrowth

private theorem ng_emission (q : Nat → Nat) (L i : Nat)
    (hng : carry q L = 0) :
    nextColumns q L i = output q i + backOutput q L i := by
  simp only [nextColumns, hng, if_true, columnSum, reflected, backOutput]

private theorem ng_relation (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hng : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i+1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i+1) := by
  have ef := column_equation q i
  have eb := back_column_equation q L i ha.2.2.2.1 hi
  have ee := ng_emission q L i hng
  omega

private theorem low_bounds (q : Nat → Nat) (i : Nat) :
    10 * carry q (i+1) ≤ q i + carry q i ∧
    q i + carry q i ≤ 10 * carry q (i+1) + 9 := by
  have he := column_equation q i
  have ho := output_bounded q i
  omega

private theorem back_bounds (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) :
    10 * backCarry q L i ≤ q i + backCarry q L (i+1) ∧
    q i + backCarry q L (i+1) ≤ 10 * backCarry q L i + 9 := by
  have he := back_column_equation q L i ha.2.2.2.1 hi
  have ho := output_bounded q (L-1-i)
  change backOutput q L i ≤ 9 at ho
  omega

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

theorem growing_nine_zero_double_small_impossible (e d u : Nat → Nat) (N i : Nat)
    (he : Admissible N e) (hd : Admissible (N+1) d)
    (hu : Admissible (N+1) u) (hi : i+1<N)
    (hEGrow : carry e N=1) (hDNG : carry d (N+1)=0)
    (hED : nextColumns e N (i+1)=d (i+1))
    (hDU : nextColumns d (N+1) (i+1)=u (i+1))
    (hENine : e i=9) (hEBack : backCarry e N i=0)
    (hDLow : carry d (i+1)=0)
    (hDBack : backCarry d (N+1) (i+1)=0)
    (hUBack : backCarry u (N+1) (i+1)=0) : False := by
  have hEReflected :
      10*backCarry e N i≤e i+backCarry e N (i+1) ∧
      e i+backCarry e N (i+1)≤10*backCarry e N i+9 :=
    back_bounds e N i he (by omega)
  have hEBackNext : backCarry e N (i+1)=0 := by omega
  have hPreviousIndex : i+1-1=i := by omega
  have hNextIndex : i+1+1=i+2 := by omega
  have hGrowth := growth_identity e N (i+1) he hEGrow (by omega) hi
  change nextColumns e N (i+1)+10*backCarry e N (i+1-1)=
    output e (i+1)+e (i+1-1)+backCarry e N (i+1) at hGrowth
  rw [hPreviousIndex,hED] at hGrowth
  have hDLower : 9≤d (i+1) := by omega
  have hDReflected :
      10*backCarry d (N+1) (i+1)≤d (i+1)+backCarry d (N+1) (i+2) ∧
      d (i+1)+backCarry d (N+1) (i+2)≤10*backCarry d (N+1) (i+1)+9 := by
    simpa only [hNextIndex] using (back_bounds d (N+1) (i+1) hd (by omega))
  have hDNine : d (i+1)=9 := by omega
  have hDBackNext : backCarry d (N+1) (i+2)=0 := by omega
  have hDLowBounds :
      10*carry d (i+2)≤d (i+1)+carry d (i+1) ∧
      d (i+1)+carry d (i+1)≤10*carry d (i+2)+9 := by
    simpa only [hNextIndex] using (low_bounds d (i+1))
  have hDLowNext : carry d (i+2)=0 := by omega
  have hNG := ng_relation d (N+1) (i+1) hd (by omega) hDNG
  rw [hDU] at hNG
  have hEquation :
      u (i+1)+10*(carry d (i+2)+backCarry d (N+1) (i+1))=
      2*d (i+1)+carry d (i+1)+backCarry d (N+1) (i+2) := by
    simpa only [hNextIndex] using hNG
  have hUEighteen : u (i+1)=18 := by omega
  have hUReflected :
      10*backCarry u (N+1) (i+1)≤u (i+1)+backCarry u (N+1) (i+2) ∧
      u (i+1)+backCarry u (N+1) (i+2)≤10*backCarry u (N+1) (i+1)+9 := by
    simpa only [hNextIndex] using (back_bounds u (N+1) (i+1) hu (by omega))
  omega

end P196.Direct196Nongrowth.GrowingNineZeroDoubleSmall
