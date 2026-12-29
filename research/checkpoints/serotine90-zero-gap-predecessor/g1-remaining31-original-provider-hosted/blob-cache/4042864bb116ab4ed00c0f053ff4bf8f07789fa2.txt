import P196.Direct196Nongrowth.Earlier000Terminal100NineFourth

/-! SOURCE_ONLY_UNCOMPILED.
Interface inspection only: the current full21/full22 contract supplies width,
whereas the pre-palindrome all-low bound comes from the original global hit.
The hpal argument below is not an argument of the current full22 theorem. -/
namespace P196.Direct196Nongrowth.TerminalFourthLowGlobalInterface
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier000Terminal100NineFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000

/-- The retained original terminal contract already makes index4 active. -/
theorem terminal_contract_four_active
    (T L W Z : Nat) (p g d : Nat → Nat)
    (hContract : TerminalThirdNineContract T L W Z p g d) : 4 < Z := by
  have hL5 : 5 ≤ L := hContract.1.2.1
  have hWL : W = L := hContract.1.1.1.1
  have hZW : Z = W + 1 := hContract.2.1.2.1
  omega

/-- Original next-palindrome plus final nongrowth gives every active D bound. -/
theorem terminal_fourth_low_of_global_hit
    (T L W Z : Nat) (p g d : Nat → Nat)
    (hd : Canonical (orbit 196 T) d Z)
    (hContract : TerminalThirdNineContract T L W Z p g d)
    (hFlat : carry (columnSum d Z) Z = 0)
    (hpal : Palindrome (orbit 196 (T + 1))) :
    (∀ i, i < Z → columnSum d Z i ≤ 9) ∧ columnSum d Z 4 ≤ 9 := by
  have hLow : ∀ i, i < Z → columnSum d Z i ≤ 9 := by
    apply (step_palindrome_iff_no_overflow d Z hd.1 hd.2.1 hd.2.2.1 hFlat).mp
    rw [hd.2.2.2]
    exact hpal
  exact ⟨hLow, hLow 4 (terminal_contract_four_active T L W Z p g d hContract)⟩

#print axioms terminal_contract_four_active
#print axioms terminal_fourth_low_of_global_hit
end P196.Direct196Nongrowth.TerminalFourthLowGlobalInterface
