import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A02B00
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A02B01
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A02B02
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A02B03
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A02B04
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A02B05
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A02B06
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A02B07
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A02B08
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A02B10
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A02B11
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A02B12
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A02B13
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A02B14
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A02B15
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A02B16
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A02B17
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A02B18

/-! Symbolic assembly of18 non-nine second coefficients for first
coefficient2. No trajectory decision occurs in this module. -/
namespace NeutralNineBoundaryClock.EighteenLiteral

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Reuse the disjoint fixed-pair certificates for this row. -/
theorem fresh_row02_rejects (b t : Nat)
    (hb : b < 19) (hbnine : b ≠ 9) (ht : t < 76) :
    NeutralNineBoundaryClock.NineteenLiteral.originalFollows 228 t
      ([2,b]++List.replicate 18 9) = false := by
  have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case_a02_b00_follows_228_eq_false ⟨t,ht⟩
  · exact case_a02_b01_follows_228_eq_false ⟨t,ht⟩
  · exact case_a02_b02_follows_228_eq_false ⟨t,ht⟩
  · exact case_a02_b03_follows_228_eq_false ⟨t,ht⟩
  · exact case_a02_b04_follows_228_eq_false ⟨t,ht⟩
  · exact case_a02_b05_follows_228_eq_false ⟨t,ht⟩
  · exact case_a02_b06_follows_228_eq_false ⟨t,ht⟩
  · exact case_a02_b07_follows_228_eq_false ⟨t,ht⟩
  · exact case_a02_b08_follows_228_eq_false ⟨t,ht⟩
  · exact case_a02_b10_follows_228_eq_false ⟨t,ht⟩
  · exact case_a02_b11_follows_228_eq_false ⟨t,ht⟩
  · exact case_a02_b12_follows_228_eq_false ⟨t,ht⟩
  · exact case_a02_b13_follows_228_eq_false ⟨t,ht⟩
  · exact case_a02_b14_follows_228_eq_false ⟨t,ht⟩
  · exact case_a02_b15_follows_228_eq_false ⟨t,ht⟩
  · exact case_a02_b16_follows_228_eq_false ⟨t,ht⟩
  · exact case_a02_b17_follows_228_eq_false ⟨t,ht⟩
  · exact case_a02_b18_follows_228_eq_false ⟨t,ht⟩

#print axioms fresh_row02_rejects

end NeutralNineBoundaryClock.EighteenLiteral
