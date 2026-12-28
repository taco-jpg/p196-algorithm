import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. A generic one-step output with initial coefficients
1,8 has third coefficient at most17. Width3 is permitted.
Five private declarations and the growing-outer proof prefix are copied
literally from source6d12c08f750f0fb16d2bc8b299b4d50c0ca130de.
That donor is source-reviewed, with native acceptance still pending here.
The only import is the fixed Foundation module; no global196 claim is made.
-/
namespace P196.Direct196Nongrowth.IncomingOneEightThirdUpper
open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem scalar_window (digit c value : Nat)
    (hd : digit ≤ 9) (he : digit + 10*c = value) :
    10*c ≤ value ∧ value ≤ 9+10*c := by
  omega

private theorem low_window (q : Nat → Nat) (i : Nat) :
    10*carry q (i+1) ≤ q i+carry q i ∧
      q i+carry q i ≤ 9+10*carry q (i+1) := by
  exact scalar_window (output q i) (carry q (i+1))
    (q i+carry q i) (output_bounded q i) (column_equation q i)

private theorem reflected_window (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    10*backCarry q L i ≤ q i+backCarry q L (i+1) ∧
      q i+backCarry q L (i+1) ≤ 9+10*backCarry q L i := by
  exact scalar_window (backOutput q L i) (backCarry q L i)
    (q i+backCarry q L (i+1))
    (output_bounded q (L-1-i))
    (back_column_equation q L i ha.2.2.2.1 hi)

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem scalar_outer_one (a c : Nat)
    (ha : 0<a) (hc : c≤1) (he : 1+10*c=a+1) :
    a=10 ∧ c=1 := by
  omega

private theorem scalar_second_eight (a c b n : Nat)
    (hc : c≤1) (hb : b≤1) (hn : n≤1)
    (hBackLow : 10*b≤a+n) (hBackHigh : a+n≤9+10*b)
    (he : 8+10*(c+1)=a+10+1+b) :
    (a=7 ∧ c=0 ∧ b=0) ∨ (a=16 ∧ c=1 ∧ b=1) := by
  have hCCases : c=0 ∨ c=1 := by omega
  have hBCases : b=0 ∨ b=1 := by omega
  rcases hCCases with hC0 | hC1 <;>
    rcases hBCases with hB0 | hB1 <;> omega

private theorem scalar_third_after_seven (u a c b : Nat)
    (hb : b≤1) (hHigh : a≤9+10*c)
    (he : u+10*c=a+7+b) : u≤17 := by
  omega

private theorem scalar_third_after_sixteen (u a c b : Nat)
    (hb : b≤1) (hHigh : a+1≤9+10*c)
    (he : u+10*(c+1)=a+16+1+b) : u≤16 := by
  omega

/-- Every one-step output beginning1,8 has third coefficient at most17. -/
theorem incoming_one_eight_third_upper
    (a : Nat → Nat) (N : Nat) (ha : Admissible N a) (hN : 3≤N)
    (h0 : nextColumns a N 0=1)
    (h1 : nextColumns a N 1=8) :
    nextColumns a N 2≤17 := by
  have hFinal := carry_bounded a N ha.2.2.1 N (Nat.le_refl N)
  have hGrow : carry a N=1 := by
    by_cases hZero : carry a N=0
    · have hBack0 : backCarry a N 0=0 := by
        simpa only [backCarry, Nat.sub_zero] using hZero
      have hBackEq := back_column_equation a N 0 ha.2.2.2.1 ha.1
      have hBackBound : backOutput a N 0≤9 :=
        output_bounded a (N-1-0)
      rw [hBack0] at hBackEq
      have hA0Bound : a 0≤9 := by omega
      have hLowEq := column_equation a 0
      change output a 0+10*carry a 1=a 0 at hLowEq
      have hCarry1 : carry a 1=0 := by omega
      have hCarry0 : carry a 0=0 := rfl
      have hNoGrow := next_column_no_overflow a N 0 ha.1 ha.2.2.2.1 hZero
      simp only [Nat.zero_add, Nat.sub_zero, hCarry0, hCarry1, hZero,
        h0, Nat.mul_zero, Nat.add_zero] at hNoGrow
      have hPos : 0<a 0 := ha.2.1
      omega
    · omega
  have hOuter := next_column_overflow_outer a N ha.1 hGrow
  rw [h0] at hOuter
  have hLowOneBound := carry_bounded a N ha.2.2.1 1 (by omega)
  obtain ⟨hA0,hLow1⟩ := scalar_outer_one (a 0) (carry a 1)
    ha.2.1 hLowOneBound hOuter
  have hBack0 : backCarry a N 0=1 := by
    simpa only [backCarry, Nat.sub_zero] using hGrow
  have hOne := growing_balance a N 1 ha (by decide) (by omega) hGrow
  change nextColumns a N 1+10*(carry a 2+backCarry a N 0)=
    a 1+a 0+carry a 1+backCarry a N 1 at hOne
  rw [h1,hBack0,hA0,hLow1] at hOne
  have hBackOne := reflected_window a N 1 ha (by omega)
  have hLowTwoBound := carry_bounded a N ha.2.2.1 2 (by omega)
  have hBackOneBound := backCarry_bounded a N 1 ha.2.2.1
  have hBackTwoBound := backCarry_bounded a N 2 ha.2.2.1
  have hSecond := scalar_second_eight (a 1) (carry a 2)
    (backCarry a N 1) (backCarry a N 2) hLowTwoBound
    hBackOneBound hBackTwoBound hBackOne.1 hBackOne.2 hOne
  have hTwo := growing_balance a N 2 ha (by decide) (by omega) hGrow
  change nextColumns a N 2+10*(carry a 3+backCarry a N 1)=
    a 2+a 1+carry a 2+backCarry a N 2 at hTwo
  have hHighTwo := (low_window a 2).2
  rcases hSecond with ⟨hA1,hLow2,hBack1⟩ | ⟨hA1,hLow2,hBack1⟩
  · rw [hA1,hLow2,hBack1] at hTwo
    rw [hLow2] at hHighTwo
    simp only [Nat.add_zero] at hTwo hHighTwo
    exact scalar_third_after_seven (nextColumns a N 2) (a 2)
      (carry a 3) (backCarry a N 2) hBackTwoBound hHighTwo hTwo
  · rw [hA1,hLow2,hBack1] at hTwo
    rw [hLow2] at hHighTwo
    have hUpper := scalar_third_after_sixteen (nextColumns a N 2) (a 2)
      (carry a 3) (backCarry a N 2) hBackTwoBound hHighTwo hTwo
    exact Nat.le_trans hUpper (by decide)

#print axioms incoming_one_eight_third_upper
end P196.Direct196Nongrowth.IncomingOneEightThirdUpper
