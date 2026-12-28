import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED.
A local two-nongrowth column consequence. The original U3=11 branch uses
this at i=4. The incoming bound 1<=U4<=12 is not needed: the retained
lower/reflected carry ports alone imply 4<=U4<=11. No actual-history
selection, future guard, or further-row occurrence is asserted. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

namespace P196.Direct196Nongrowth.NongrowingOneZeroReflectedBounds

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem nongrowing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i < L) (hGrow : carry q L = 0) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L i) =
      2 * q i + carry q i + backCarry q L (i + 1) := by
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hGrow
  have hind : L - 1 - i = L - (i + 1) := by omega
  rw [hind] at he
  exact he

private theorem column_constraints (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧
    backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤10*carry q (i+1)+9 ∧
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤10*backCarry q L i+9 := by
  have hBound := ha.2.2.1 i hi
  have hLow := carry_bounded q L ha.2.2.1 i (by omega)
  have hLowNext := carry_bounded q L ha.2.2.1 (i+1) (by omega)
  have hBack := back_bit q L i ha
  have hBackNext := back_bit q L (i+1) ha
  have hLEq := column_equation q i
  have hLBound := output_bounded q i
  have hBEq := back_column_equation q L i ha.2.2.2.1 hi
  have hBBound : backOutput q L i≤9 := output_bounded q (L-1-i)
  have hOrdLower : 10 * carry q (i + 1) ≤ q i + carry q i := by
    calc
      10 * carry q (i + 1) ≤ output q i + 10 * carry q (i + 1) :=
        Nat.le_add_left _ _
      _ = q i + carry q i := hLEq
  have hOrdUpper : q i + carry q i ≤ 10 * carry q (i + 1) + 9 := by
    calc
      q i + carry q i = output q i + 10 * carry q (i + 1) := hLEq.symm
      _ ≤ 9 + 10 * carry q (i + 1) := Nat.add_le_add_right hLBound _
      _ = 10 * carry q (i + 1) + 9 := Nat.add_comm _ _
  have hBackLower : 10 * backCarry q L i ≤ q i + backCarry q L (i + 1) := by
    calc
      10 * backCarry q L i ≤ backOutput q L i + 10 * backCarry q L i :=
        Nat.le_add_left _ _
      _ = q i + backCarry q L (i + 1) := hBEq
  have hBackUpper : q i + backCarry q L (i + 1) ≤ 10 * backCarry q L i + 9 := by
    calc
      q i + backCarry q L (i + 1) = backOutput q L i + 10 * backCarry q L i :=
        hBEq.symm
      _ ≤ 9 + 10 * backCarry q L i := Nat.add_le_add_right hBBound _
      _ = 10 * backCarry q L i + 9 := Nat.add_comm _ _
  exact ⟨hBound, hLow, hLowNext, hBack, hBackNext,
    hOrdLower, hOrdUpper, hBackLower, hBackUpper⟩

private theorem zero_one_bound (x y n a b : Nat)
    (ha : a ≤ 1) (hb : b ≤ 1)
    (hX : x + a ≤ 9) (hY : 10 ≤ y + b)
    (hEq : y + 10 * n = 2 * x + 1 + a) :
    4 ≤ x ∧ x ≤ 9 ∧ 9 ≤ y := by
  omega

private theorem one_back_low_one (x n a : Nat)
    (hn : n ≤ 1) (ha : a ≤ 1)
    (hBack : 10 ≤ x + a) (hOrd : x + 1 ≤ 10 * n + 9) :
    9 ≤ x ∧ n = 1 := by
  omega

private theorem zero_back_low_zero (x n a : Nat)
    (hOrd : 10 * n ≤ x) (hBack : x + a ≤ 9) :
    x ≤ 9 ∧ n = 0 := by
  omega

private theorem small_double (y z b : Nat)
    (hz : z ≤ 9) (hEq : z = 2 * y + b) : y ≤ 4 := by
  omega

private theorem source_of_small_image (x y a : Nat)
    (hy : y ≤ 4) (hEq : y + 20 = 2 * x + 1 + a) : x ≤ 11 := by
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "OneZero R2: private helpers complete"
  out.flush

/-- Two exact nongrowing column maps with lower carries 1,0,0.
The reflected alternatives are 0,1,free or 1,0,0. No incoming-word bound,
next-column map, future guard, or selected history is an assumption.
All reflected indices in the public interface are explicit carry indices. -/
theorem nongrowing_one_zero_reflected_bounds
    (u v r : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hv : Admissible L v) (hr : Admissible L r)
    (hi : i < L)
    (hUNg : carry u L = 0) (hVNg : carry v L = 0)
    (hUV : v i = nextColumns u L i) (hVR : r i = nextColumns v L i)
    (hLow : carry u i = 1 ∧ carry v i = 0 ∧ carry r i = 0)
    (hReflected :
      (carry u (L - i) = 0 ∧ carry v (L - i) = 1) ∨
      (carry u (L - i) = 1 ∧ carry v (L - i) = 0 ∧ carry r (L - i) = 0)) :
    4 ≤ u i ∧ u i ≤ 11 ∧
    ((carry u (L - i) = 0 ∧ carry v (L - i) = 1 ∧
        u i ≤ 9 ∧ 9 ≤ v i ∧
        v i + 10 * carry u (i + 1) =
          2 * u i + 1 + carry u (L - (i + 1)) ∧
        r i + 10 * (carry v (i + 1) + 1) =
          2 * v i + carry v (L - (i + 1)) ∧
        (u i = 9 →
          carry u (L - (i + 1)) = 0 ∧ carry u (i + 1) = 1 ∧
          v i = 9 ∧ carry v (L - (i + 1)) = 1 ∧ carry v (i + 1) = 0 ∧
          r i = 9 ∧ carry r (i + 1) = 0 ∧
          carry r (L - i) = carry r (L - (i + 1)))) ∨
      (carry u (L - i) = 1 ∧ carry v (L - i) = 0 ∧ carry r (L - i) = 0 ∧
        9 ≤ u i ∧ v i ≤ 4 ∧ r i ≤ 9 ∧
        carry u (i + 1) = 1 ∧ carry v (i + 1) = 0 ∧ carry r (i + 1) = 0 ∧
        v i + 20 = 2 * u i + 1 + carry u (L - (i + 1)) ∧
        r i = 2 * v i + carry v (L - (i + 1)) ∧
        r i + carry r (L - (i + 1)) ≤ 9)) := by
  have hUBound := (column_constraints u L i hu hi).1
  have hULBit := (column_constraints u L i hu hi).2.1
  have hUNBit := (column_constraints u L i hu hi).2.2.1
  have hUBBit := (column_constraints u L i hu hi).2.2.2.1
  have hUABit := (column_constraints u L i hu hi).2.2.2.2.1
  have hULo := (column_constraints u L i hu hi).2.2.2.2.2.1
  have hUHi := (column_constraints u L i hu hi).2.2.2.2.2.2.1
  have hUBLo := (column_constraints u L i hu hi).2.2.2.2.2.2.2.1
  have hUBHi := (column_constraints u L i hu hi).2.2.2.2.2.2.2.2
  have hVBound := (column_constraints v L i hv hi).1
  have hVLBit := (column_constraints v L i hv hi).2.1
  have hVNBit := (column_constraints v L i hv hi).2.2.1
  have hVBBit := (column_constraints v L i hv hi).2.2.2.1
  have hVABit := (column_constraints v L i hv hi).2.2.2.2.1
  have hVLo := (column_constraints v L i hv hi).2.2.2.2.2.1
  have hVHi := (column_constraints v L i hv hi).2.2.2.2.2.2.1
  have hVBLo := (column_constraints v L i hv hi).2.2.2.2.2.2.2.1
  have hVBHi := (column_constraints v L i hv hi).2.2.2.2.2.2.2.2
  have hRBound := (column_constraints r L i hr hi).1
  have hRLBit := (column_constraints r L i hr hi).2.1
  have hRNBit := (column_constraints r L i hr hi).2.2.1
  have hRBBit := (column_constraints r L i hr hi).2.2.2.1
  have hRABit := (column_constraints r L i hr hi).2.2.2.2.1
  have hRLo := (column_constraints r L i hr hi).2.2.2.2.2.1
  have hRHi := (column_constraints r L i hr hi).2.2.2.2.2.2.1
  have hRBLo := (column_constraints r L i hr hi).2.2.2.2.2.2.2.1
  have hRBHi := (column_constraints r L i hr hi).2.2.2.2.2.2.2.2
  rcases hLow with ⟨hUL, hVL, hRL⟩
  rw [hUL] at hULo hUHi
  rw [hVL, Nat.add_zero] at hVLo hVHi
  rw [hRL, Nat.add_zero] at hRLo hRHi
  have hUEq := nongrowing_balance u L i hu hi hUNg
  have hVEq := nongrowing_balance v L i hv hi hVNg
  rw [← hUV, hUL] at hUEq
  rw [← hVR, hVL, Nat.add_zero] at hVEq
  change
    (backCarry u L i = 0 ∧ backCarry v L i = 1) ∨
    (backCarry u L i = 1 ∧ backCarry v L i = 0 ∧ backCarry r L i = 0)
    at hReflected
  rcases hReflected with hA | hB
  · rcases hA with ⟨hUB, hVB⟩
    have hUX : u i + backCarry u L (i + 1) ≤ 9 := by omega
    have hVY : 10 ≤ v i + backCarry v L (i + 1) := by omega
    have hUEqA :
        v i + 10 * carry u (i + 1) = 2 * u i + 1 + backCarry u L (i + 1) := by
      omega
    have hVEqA :
        r i + 10 * (carry v (i + 1) + 1) =
          2 * v i + backCarry v L (i + 1) := by
      omega
    have hBounds := zero_one_bound (u i) (v i) (carry u (i + 1))
      (backCarry u L (i + 1)) (backCarry v L (i + 1))
      hUABit hVABit hUX hVY hUEqA
    refine ⟨hBounds.1, by have h := hBounds.2.1; omega,
      Or.inl ⟨hUB, hVB, hBounds.2.1, hBounds.2.2, hUEqA, hVEqA, ?_⟩⟩
    intro hNine
    have hUA : backCarry u L (i + 1) = 0 := by omega
    have hUN : carry u (i + 1) = 1 := by omega
    have hVNine : v i = 9 := by omega
    have hVA : backCarry v L (i + 1) = 1 := by omega
    have hVN : carry v (i + 1) = 0 := by omega
    have hRNine : r i = 9 := by omega
    have hRN : carry r (i + 1) = 0 := by omega
    have hRMatched : backCarry r L i = backCarry r L (i + 1) := by omega
    exact ⟨hUA, hUN, hVNine, hVA, hVN, hRNine, hRN, hRMatched⟩
  · rcases hB with ⟨hUB, hVB, hRB⟩
    have hUBack : 10 ≤ u i + backCarry u L (i + 1) := by omega
    have hUOne := one_back_low_one (u i) (carry u (i + 1))
      (backCarry u L (i + 1)) hUNBit hUABit hUBack hUHi
    have hVBack : v i + backCarry v L (i + 1) ≤ 9 := by omega
    have hVZero := zero_back_low_zero (v i) (carry v (i + 1))
      (backCarry v L (i + 1)) hVLo hVBack
    have hRBack : r i + backCarry r L (i + 1) ≤ 9 := by omega
    have hRZero := zero_back_low_zero (r i) (carry r (i + 1))
      (backCarry r L (i + 1)) hRLo hRBack
    have hVEqB : r i = 2 * v i + backCarry v L (i + 1) := by
      have hNext := hVZero.2
      omega
    have hVFour := small_double (v i) (r i)
      (backCarry v L (i + 1)) hRZero.1 hVEqB
    have hUEqB : v i + 20 = 2 * u i + 1 + backCarry u L (i + 1) := by
      have hNext := hUOne.2
      omega
    have hUEleven := source_of_small_image (u i) (v i)
      (backCarry u L (i + 1)) hVFour hUEqB
    exact ⟨by have h := hUOne.1; omega, hUEleven,
      Or.inr ⟨hUB, hVB, hRB, hUOne.1, hVFour, hRZero.1,
        hUOne.2, hVZero.2, hRZero.2, hUEqB, hVEqB, hRBack⟩⟩

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "OneZero R2: public theorem elaborated"
  out.flush

#print axioms nongrowing_one_zero_reflected_bounds
end P196.Direct196Nongrowth.NongrowingOneZeroReflectedBounds
