import P196.Orbit196.NongrowthWindows.Incoming.ThreeStepExteriorCore

/-!
Actual-clock use of the three-incoming exterior-digit obstruction.
No family equality, chosen inverse allocation, or first-hit assumption
is needed here. The three earlier values are the actual orbit iterates.
SOURCE_ONLY_UNCOMPILED, selecting the explicit width-projection repair
of KFourThreeIncomingCore; no failed object is reused.
-/
namespace Direct196Nongrowth.KFourThreeIncomingActualClock

open Lychrel196 DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false

/-- The six exterior digits cannot occur in a canonical original196 row
at any clock at least three. The input row and all three earlier clocks
remain the displayed actual iterates. -/
theorem actual_clock_exterior_obstruction
    (k W : Nat) (b : Nat → Nat) (hk : 3 ≤ k)
    (hb : Canonical (orbit 196 k) b W)
    (h0 : b 0 = 2) (hN : b (W - 1) = 3)
    (h1 : b 1 = 2) (hR1 : b (W - 2) = 2)
    (h2 : b 2 = 5) (hR2 : b (W - 3) = 4) : False := by
  have h3 : (k - 3) + 1 = k - 2 := by omega
  have h2time : (k - 2) + 1 = k - 1 := by omega
  have h1time : (k - 1) + 1 = k := by omega
  have e3 : step (orbit 196 (k - 3)) = orbit 196 (k - 2) := by
    rw [← h3] <;> rfl
  have e2 : step (orbit 196 (k - 2)) = orbit 196 (k - 1) := by
    rw [← h2time] <;> rfl
  have e1 : step (orbit 196 (k - 1)) = orbit 196 k := by
    rw [← h1time] <;> rfl
  exact KFourThreeIncomingCore.three_incoming_obstruction
    (orbit 196 k) W (orbit 196 (k - 1)) (orbit 196 (k - 2))
    (orbit 196 (k - 3)) b hb h0 hN h1 hR1 h2 hR2 e1 e2 e3

/-- The pair sums 5/4/9 exclude the specific low allocation 2/2/5 at
an actual clock at least three. All other digit allocations remain open. -/
theorem actual_clock_sum549_not_low225
    (k W : Nat) (b : Nat → Nat) (hk : 3 ≤ k)
    (hb : Canonical (orbit 196 k) b W)
    (hB0 : columnSum b W 0 = 5)
    (hB1 : columnSum b W 1 = 4)
    (hB2 : columnSum b W 2 = 9) :
    ¬ (b 0 = 2 ∧ b 1 = 2 ∧ b 2 = 5) := by
  rintro ⟨h0, h1, h2⟩
  have pair0 : b 0 + b (W - 1) = 5 := by
    simpa only [columnSum, reflected, Nat.sub_zero] using hB0
  have sub1 : W - 1 - 1 = W - 2 := by omega
  have pair1 : b 1 + b (W - 2) = 4 := by
    simpa only [columnSum, reflected, sub1] using hB1
  have sub2 : W - 1 - 2 = W - 3 := by omega
  have pair2 : b 2 + b (W - 3) = 9 := by
    simpa only [columnSum, reflected, sub2] using hB2
  have hN : b (W - 1) = 3 := by omega
  have hR1 : b (W - 2) = 2 := by omega
  have hR2 : b (W - 3) = 4 := by omega
  exact actual_clock_exterior_obstruction k W b hk hb h0 hN h1 hR1 h2 hR2

#print axioms actual_clock_exterior_obstruction
#print axioms actual_clock_sum549_not_low225

end Direct196Nongrowth.KFourThreeIncomingActualClock
