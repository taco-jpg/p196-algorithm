import P196.Direct196Nongrowth.GrowingEighteenTwelveAdjacentGuards
import P196.Direct196Nongrowth.NongrowingFourTenSmallFuture

/-! SOURCE_ONLY_UNCOMPILED. Previous-Q-one composition of the existing two full12 bounds. Current Q is forced to zero by its actual reflected equation; following S/V reflected carries remain free. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GrowingOneZeroFutureBacks

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

theorem growing_one_with_zero_future_backs_ports
    (q s v w : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hv : Admissible (N+1) v) (hw : Admissible (N+1) w)
    (hRoom : 0<i ∧ i<N)
    (hQGrow : carry q N=1)
    (hSNG : carry s (N+1)=0) (hVNG : carry v (N+1)=0)
    (hQS : nextColumns q N i=s i)
    (hSV : nextColumns s (N+1) i=v i)
    (hVW : nextColumns v (N+1) i=w i)
    (hQPrevious : q (i-1)=1)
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
            1≤carry v i+backCarry v (N+1) (i+1)))))) :
    q i=0 ∧ output q i=0 ∧ carry q (i+1)=0 ∧ backCarry q N i=0 ∧
    q i=10*carry q (i+1) ∧ s i=1 ∧
    carry s (i+1)=0 ∧ carry v (i+1)=0 ∧
    v i=3+backCarry s (N+1) (i+1) ∧ 3≤v i ∧ v i≤4 ∧
    w i=2*v i+backCarry v (N+1) (i+1) ∧
    w i=6+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1) ∧
    6≤w i ∧ w i≤9 ∧ i+1<N := by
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
  have hSOne : s i=1 := by omega
  have hOutputQ : output q i=0 := by omega
  have hBackQ : backCarry q N i=0 := by omega
  have hQForm : q i=10*carry q (i+1) := by omega
  have hQBackEquation := back_column_equation q N i hq.2.2.2.1 hRoom.2
  have hQBackOutput : backOutput q N i≤9 := output_bounded q (N-1-i)
  rw [hBackQ] at hQBackEquation
  have hQSmall : q i≤9 := by omega
  have hQLowAfter : carry q (i+1)=0 := by omega
  have hQZero : q i=0 := by omega
  have hVForm : v i=3+backCarry s (N+1) (i+1) := by omega
  have hVLower : 3≤v i := by omega
  have hVUpper : v i≤4 := hSmallV.1
  have hWForm : w i=2*v i+backCarry v (N+1) (i+1) := hSmallV.2.2.2
  have hWExpanded :
      w i=6+2*backCarry s (N+1) (i+1)+backCarry v (N+1) (i+1) := by omega
  have hWLower : 6≤w i := by omega
  have hWUpper : w i≤9 := hSmallV.2.2.1
  have hNextRoom : i+1<N := by
    by_cases hEq : i+1=N
    · have hZero : carry q N=0 := by simpa only [hEq] using hQLowAfter
      omega
    · omega
  exact ⟨hQZero,hOutputQ,hQLowAfter,hBackQ,hQForm,hSOne,
    hSmallS.2.1,hSmallS.2.2.1,hVForm,hVLower,hVUpper,
    hWForm,hWExpanded,hWLower,hWUpper,hNextRoom⟩

#print axioms P196.Direct196Nongrowth.GrowingOneZeroFutureBacks.growing_one_with_zero_future_backs_ports
end P196.Direct196Nongrowth.GrowingOneZeroFutureBacks
