import P196.Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
import P196.Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn

/-!
SOURCE_ONLY_UNCOMPILED. A necessary cover inside the existing SAME
growing/coupled branch. No new actual occurrence, row, or carry is chosen.
The caller supplies the already retained Third349CarryCases and g3=9.
The q3=1 subcase is not asserted to exhaust this cover.
-/
namespace Direct196Nongrowth.TwoEntryGrowingThirdCover
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.TwoEntryGrowingCoupledNineCore
open Direct196Nongrowth.TwoEntryHeadThirteenFourthGuardColumn
set_option autoImplicit false
set_option Elab.async false

theorem same_third_cover
    (W P : Nat) (q h p g : Nat → Nat)
    (ctx : SameGrowingCoupledContext W P q h p g)
    (hW : 4 ≤ W)
    (q0 : q 0 = 12) (q1 : q 1 = 1) (q2 : q 2 = 17)
    (oldThird : Third349CarryCases P P h p g)
    (g3 : g 3 = 9) :
    (((q 3 = 1 ∨ q 3 = 10) ∧ h 3 = 9) ∨
      ((q 3 = 6 ∨ q 3 = 15) ∧ h 3 = 14) ∨
      (q 3 = 18 ∧ h 3 = 17)) := by
  have old := ctx.2.2.2.2
  have hah : Admissible P h := old.1
  have hap : Admissible P p := old.2.1
  have hb := carry_bounded h P hah.2.2.1 (P - 4) (by omega)
  have pb := carry_bounded p P hap.2.2.1 (P - 4) (by omega)
  have hcases : h 3 = 9 ∨ h 3 = 14 ∨ h 3 = 17 := by
    rcases oldThird with base | fifteen | sixteen | seventeen
    · rcases base.1 with h9 | h14
      · exact Or.inl h9
      · exact Or.inr (Or.inl h14)
    · have eq := fifteen.2.2
      omega
    · rcases sixteen with ⟨_h16, _hb0, _pb0, _p12, hg4⟩
      omega
    · exact Or.inr (Or.inr seventeen.1)
  have tr := same_growing_adjacent_transition W P q h p g 3 ctx
    (by decide) (by omega)
  rcases tr with ⟨bounds, steps, eq⟩
  rcases bounds with ⟨q3bound, _q2bound, _c2bound, _c3bound,
    _c4bound, _b2bound, b3bound, b4bound⟩
  rcases steps with ⟨_priorLow, forward, priorHigh, backward⟩
  have c3 : carry q 3 = 1 := by
    change (q 2 + (q 1 + (q 0 + 0) / 10) / 10) / 10 = 1
    rw [q0, q1, q2]
    rfl
  change carry q 4 = (q 3 + carry q 3) / 10 at forward
  change carry q (W - 3 + 1) =
    (q 2 + carry q (W - 3)) / 10 at priorHigh
  have b2 : carry q (W - 3 + 1) = 1 := by
    rw [q2] at priorHigh
    omega
  change h 3 + 10 * (carry q 4 + carry q (W - 3 + 1)) =
    q 3 + q 2 + carry q 3 + carry q (W - 3) at eq
  rw [q2, c3, b2] at eq
  rw [c3] at forward
  rcases hcases with h9 | h14 | h17
  · exact Or.inl ⟨by omega, h9⟩
  · exact Or.inr (Or.inl ⟨by omega, h14⟩)
  · exact Or.inr (Or.inr ⟨by omega, h17⟩)

#print axioms same_third_cover
end Direct196Nongrowth.TwoEntryGrowingThirdCover
