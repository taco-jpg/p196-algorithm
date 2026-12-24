import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A00B00
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A00B01
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A00B02
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A00B03
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A00B04
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A00B05
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A00B06
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A00B07
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A00B08
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A00B10
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A00B11
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A00B12
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A00B13
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A00B14
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A00B15
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A00B16
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A00B17
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A00B18

/-! Symbolic assembly of18 non-nine second coefficients for first
coefficient0. No trajectory decision occurs in this module. -/
namespace NeutralNineBoundaryClock.EighteenLiteral

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Reuse the disjoint fixed-pair certificates for this row. -/
theorem fresh_row00_rejects (b t : Nat)
    (hb : b < 19) (hbnine : b ≠ 9) (ht : t < 76) :
    NeutralNineBoundaryClock.NineteenLiteral.originalFollows 228 t
      ([0,b]++List.replicate 18 9) = false := by
  have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case_a00_b00_follows_228_eq_false ⟨t,ht⟩
  · exact case_a00_b01_follows_228_eq_false ⟨t,ht⟩
  · exact case_a00_b02_follows_228_eq_false ⟨t,ht⟩
  · exact case_a00_b03_follows_228_eq_false ⟨t,ht⟩
  · exact case_a00_b04_follows_228_eq_false ⟨t,ht⟩
  · exact case_a00_b05_follows_228_eq_false ⟨t,ht⟩
  · exact case_a00_b06_follows_228_eq_false ⟨t,ht⟩
  · exact case_a00_b07_follows_228_eq_false ⟨t,ht⟩
  · exact case_a00_b08_follows_228_eq_false ⟨t,ht⟩
  · exact case_a00_b10_follows_228_eq_false ⟨t,ht⟩
  · exact case_a00_b11_follows_228_eq_false ⟨t,ht⟩
  · exact case_a00_b12_follows_228_eq_false ⟨t,ht⟩
  · exact case_a00_b13_follows_228_eq_false ⟨t,ht⟩
  · exact case_a00_b14_follows_228_eq_false ⟨t,ht⟩
  · exact case_a00_b15_follows_228_eq_false ⟨t,ht⟩
  · exact case_a00_b16_follows_228_eq_false ⟨t,ht⟩
  · exact case_a00_b17_follows_228_eq_false ⟨t,ht⟩
  · exact case_a00_b18_follows_228_eq_false ⟨t,ht⟩

#print axioms fresh_row00_rejects

end NeutralNineBoundaryClock.EighteenLiteral
