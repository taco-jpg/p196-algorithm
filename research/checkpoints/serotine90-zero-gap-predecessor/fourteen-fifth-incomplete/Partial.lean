import P196.Direct196Nongrowth.Earlier000NineFourthScalar

/-! SOURCE_ONLY_UNCOMPILED research checkpoint.
Scalar component of a proposed terminal D2=1,G3=14 exclusion.
The actual same-ancestor attachment is not included in this checkpoint. -/
namespace P196.Direct196Nongrowth.Earlier000HighFourteenFifthObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 200000

private theorem scalar_two_rows
    (a b c x y z : Nat)
    (hA : 0 = (a + x) / 10)
    (hB : 0 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b + 10 * ((a + 1) / 10) = 2 * a + 1 + x)
    (hBC : c + 10 * (b / 10) = 2 * b + y) :
    a ≤ 1 ∧ b ≤ 4 := by
  have ha : a ≤ 9 := by omega
  have hb : b ≤ 9 := by omega
  have hc : c ≤ 9 := by omega
  have hBQ : b / 10 = 0 := by omega
  rw [hBQ] at hBC
  have hb4 : b ≤ 4 := by omega
  refine ⟨?_, hb4⟩
  by_cases ha9 : a = 9
  · rw [ha9] at hAB
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMul] at hAB
    omega
  · have hAQ : (a + 1) / 10 = 0 := by omega
    rw [hAQ] at hAB
    omega

theorem reverse_zero_fifth_small
    (a b c x y z : Nat)
    (hA : 0 = (a + x) / 10)
    (hB : 0 = (b + y) / 10)
    (hC : 0 = (c + z) / 10)
    (hAB : b + 10 * ((a + 1) / 10) = 2 * a + 1 + x)
    (hBC : c + 10 * (b / 10) = 2 * b + y) :
    a ≤ 1 ∧ b ≤ 4 :=
  scalar_two_rows a b c x y z hA hB hC hAB hBC

#print axioms reverse_zero_fifth_small
end P196.Direct196Nongrowth.Earlier000HighFourteenFifthObstruction
