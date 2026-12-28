import P196.Direct196Nongrowth.GrowingEighteenTwelveAdjacentGuards
import P196.Direct196Nongrowth.NongrowingFourTenSmallFuture

/-! SOURCE_ONLY_UNCOMPILED. Composition of existing guarded and zero-back bounds excludes the previous-Q-two row. Existing supplier proofs are reused. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GrowingTwoZeroFutureBacks

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

theorem growing_two_with_zero_future_backs_impossible
    (q s v w : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hv : Admissible (N+1) v) (hw : Admissible (N+1) w)
    (hRoom : 0<i ∧ i<N)
    (hQGrow : carry q N=1)
    (hSNG : carry s (N+1)=0) (hVNG : carry v (N+1)=0)
    (hQS : nextColumns q N i=s i)
    (hSV : nextColumns s (N+1) i=v i)
    (hVW : nextColumns v (N+1) i=w i)
    (hQPrevious : q (i-1)=2)
    (hLow : carry q i=0 ∧ carry s i=1 ∧ carry v i=0)
    (hBack : backCarry q N (i-1)=0 ∧
      backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0 ∧
      backCarry w (N+1) i=0)
    (hGuard : (s i%5=0 ∨
      (s i%5=1 ∧ 2*(carry s i+backCarry s (N+1) (i+1))+
        (carry v i+backCarry v (N+1) (i+1))≤5) ∨
      (s i%5=2 ∧ carry s i+backCarry s (N+1) (i+1)=0 ∧
        carry v i+backCarry v (N+1) (i+1)≤1) ∨
      (s i%5=4 ∧
        (carry s i+backCarry s (N+1) (i+1)=2 ∨
          (carry s i+backCarry s (N+1) (i+1)=1 ∧
            1≤carry v i+backCarry v (N+1) (i+1)))))) : False := by
  have hSmallS :=
    GrowingEighteenTwelveAdjacentGuards.nongrowing_lower_one_zero_backs_guarded_small
      s v (N+1) i hs hv (by omega) hSNG hSV
      ⟨hLow.2.1,hLow.2.2⟩ ⟨hBack.2.1,hBack.2.2.1⟩ hGuard
  have hSmallV :=
    NongrowingFourTenSmallFuture.nongrowing_two_zero_backs_small
      v w (N+1) i hv hw (by omega) hVNG hVW
      hLow.2.2 hBack.2.2.1 hBack.2.2.2
  have hSUpper : s i≤1 := by omega
  have hQColumn := column_equation q i
  have hQBalance := growing_balance q N i hq hRoom.1 hRoom.2 hQGrow
  rw [hQS,hQPrevious,hLow.1,hBack.1] at hQBalance
  rw [hLow.1] at hQColumn
  have hSLower : 2≤s i := by omega
  omega

#print axioms P196.Direct196Nongrowth.GrowingTwoZeroFutureBacks.growing_two_with_zero_future_backs_impossible
end P196.Direct196Nongrowth.GrowingTwoZeroFutureBacks
