import P196.Direct196Nongrowth.NongrowingOneZeroReflectedBounds

/-! SOURCE_ONLY_UNCOMPILED.
The reflected011 arm uses exactly three admissible SAME-width rows,
three nongrowth clocks, two current maps, lower100, and a non-nine
current output from R. Following reflected carries remain free.
The existing public full15 is reused without a proof replay. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

namespace P196.Direct196Nongrowth.NongrowingReflectedZeroOneOneHighExit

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

private theorem reflected_one_not_nine_high
    (r rn rb z : Nat)
    (hBit : rb ≤ 1) (hBack : 10 ≤ r + rb) (hLow : 10 * rn ≤ r)
    (hBalance : z + 10 * (rn + 1) = 2 * r + rb) (hNot : z ≠ 9) :
    10 ≤ r := by
  by_cases hSmall : r ≤ 9
  · have hNine : r = 9 := by omega
    have hRN : rn = 0 := by omega
    have hRB : rb = 1 := by omega
    have hZ : z = 9 := by omega
    exact False.elim (hNot hZ)
  · omega

private theorem high_image_source
    (v r vn vb : Nat)
    (hVN : vn ≤ 1) (hVB : vb ≤ 1) (hR : 10 ≤ r)
    (hUpper : v ≤ 10 * vn + 9)
    (hBalance : r + 10 * (vn + 1) = 2 * v + vb) :
    15 ≤ v ∧ vn = 1 := by
  have hOne : vn = 1 := by
    by_cases hZero : vn = 0
    · omega
    · omega
  exact ⟨by omega, hOne⟩

private theorem zero_next_of_eight
    (u n : Nat) (hU : u ≤ 8) (hLow : 10 * n ≤ u + 1) :
    n = 0 := by
  omega

private theorem one_next_of_ten
    (r n : Nat) (hN : n ≤ 1) (hR : 10 ≤ r) (hHigh : r ≤ 10 * n + 9) :
    n = 1 := by
  omega

private theorem source_of_fifteen
    (u v ub : Nat) (hBit : ub ≤ 1) (hV : 15 ≤ v)
    (hBalance : v = 2 * u + 1 + ub) :
    7 ≤ u := by
  omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "HighExit R1: private helpers complete"
  out.flush

theorem nongrowing_reflected_zero_one_one_high_exit
    (u v r : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hv : Admissible L v) (hr : Admissible L r)
    (hi : i < L)
    (hUNg : carry u L = 0) (hVNg : carry v L = 0) (hRNg : carry r L = 0)
    (hUV : v i = nextColumns u L i) (hVR : r i = nextColumns v L i)
    (hLow : carry u i = 1 ∧ carry v i = 0 ∧ carry r i = 0)
    (hReflected : carry u (L - i) = 0 ∧ carry v (L - i) = 1 ∧ carry r (L - i) = 1)
    (hNotNine : nextColumns r L i ≠ 9) :
    7 ≤ u i ∧ u i ≤ 8 ∧ 15 ≤ v i ∧ 10 ≤ r i ∧
    carry u (i + 1) = 0 ∧ carry v (i + 1) = 1 ∧ carry r (i + 1) = 1 ∧
    v i = 2 * u i + 1 + carry u (L - (i + 1)) ∧
    r i + 20 = 2 * v i + carry v (L - (i + 1)) ∧
    nextColumns r L i + 20 = 2 * r i + carry r (L - (i + 1)) := by
  have hParent :=
    NongrowingOneZeroReflectedBounds.nongrowing_one_zero_reflected_bounds
      u v r L i hu hv hr hi hUNg hVNg hUV hVR hLow
      (Or.inl ⟨hReflected.1, hReflected.2.1⟩)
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
  have hRB : backCarry r L i = 1 := hReflected.2.2
  rw [hUL] at hULo hUHi
  rw [hVL, Nat.add_zero] at hVLo hVHi
  rw [hRL, Nat.add_zero] at hRLo hRHi
  rw [hRB] at hRBLo
  have hREq := nongrowing_balance r L i hr hi hRNg
  rw [hRL, hRB, Nat.add_zero] at hREq
  have hRHigh := reflected_one_not_nine_high
    (r i) (carry r (i + 1)) (backCarry r L (i + 1)) (nextColumns r L i)
    hRABit hRBLo hRLo hREq hNotNine
  have hRN := one_next_of_ten (r i) (carry r (i + 1)) hRNBit hRHigh hRHi
  have hRFinal :
      nextColumns r L i + 20 = 2 * r i + backCarry r L (i + 1) := by
    simpa only [hRN] using hREq
  rcases hParent.2.2 with hA | hB
  · rcases hA with ⟨hUB, hVB, hUNine, hVNine, hUEq, hVEq, hUNinePorts⟩
    have hUEight : u i ≤ 8 := by
      by_cases hNine : u i = 9
      · rcases hUNinePorts hNine with ⟨_, _, _, _, _, hRNine, _, _⟩
        omega
      · omega
    have hUN := zero_next_of_eight (u i) (carry u (i + 1)) hUEight hULo
    change v i + 10 * carry u (i + 1) =
      2 * u i + 1 + backCarry u L (i + 1) at hUEq
    change r i + 10 * (carry v (i + 1) + 1) =
      2 * v i + backCarry v L (i + 1) at hVEq
    have hVHigh := high_image_source
      (v i) (r i) (carry v (i + 1)) (backCarry v L (i + 1))
      hVNBit hVABit hRHigh hVHi hVEq
    have hUFinal : v i = 2 * u i + 1 + backCarry u L (i + 1) := by
      simpa only [hUN, Nat.mul_zero, Nat.add_zero] using hUEq
    have hVFinal : r i + 20 = 2 * v i + backCarry v L (i + 1) := by
      simpa only [hVHigh.2] using hVEq
    have hUSeven := source_of_fifteen (u i) (v i)
      (backCarry u L (i + 1)) hUABit hVHigh.1 hUFinal
    exact ⟨hUSeven, hUEight, hVHigh.1, hRHigh, hUN, hVHigh.2, hRN,
      hUFinal, hVFinal, hRFinal⟩
  · have hOne := hB.1
    have hZero := hReflected.1
    omega

#eval show IO Unit from do
  let out ← IO.getStdout
  out.putStrLn "HighExit R1: public theorem elaborated"
  out.flush

#print axioms nongrowing_reflected_zero_one_one_high_exit
end P196.Direct196Nongrowth.NongrowingReflectedZeroOneOneHighExit
