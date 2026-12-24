import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A03B00
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A03B01
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A03B02
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A03B03
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A03B04
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A03B05
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A03B06
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A03B07
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A03B08
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A03B10
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A03B11
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A03B12
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A03B13
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A03B14
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A03B15
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A03B16
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A03B17
import P196.NeutralNineBoundaryClock.EighteenLiteral.Cases.A03B18

/-! Symbolic assembly of18 non-nine second coefficients for first
coefficient3. No trajectory decision occurs in this module. -/
namespace NeutralNineBoundaryClock.EighteenLiteral

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

/-- Reuse the disjoint fixed-pair certificates for this row. -/
theorem fresh_row03_rejects (b t : Nat)
    (hb : b < 19) (hbnine : b ≠ 9) (ht : t < 76) :
    NeutralNineBoundaryClock.NineteenLiteral.originalFollows 228 t
      ([3,b]++List.replicate 18 9) = false := by
  have hcases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 10 ∨ b = 11 ∨ b = 12 ∨ b = 13 ∨ b = 14 ∨ b = 15 ∨ b = 16 ∨ b = 17 ∨ b = 18 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case_a03_b00_follows_228_eq_false ⟨t,ht⟩
  · exact case_a03_b01_follows_228_eq_false ⟨t,ht⟩
  · exact case_a03_b02_follows_228_eq_false ⟨t,ht⟩
  · exact case_a03_b03_follows_228_eq_false ⟨t,ht⟩
  · exact case_a03_b04_follows_228_eq_false ⟨t,ht⟩
  · exact case_a03_b05_follows_228_eq_false ⟨t,ht⟩
  · exact case_a03_b06_follows_228_eq_false ⟨t,ht⟩
  · exact case_a03_b07_follows_228_eq_false ⟨t,ht⟩
  · exact case_a03_b08_follows_228_eq_false ⟨t,ht⟩
  · exact case_a03_b10_follows_228_eq_false ⟨t,ht⟩
  · exact case_a03_b11_follows_228_eq_false ⟨t,ht⟩
  · exact case_a03_b12_follows_228_eq_false ⟨t,ht⟩
  · exact case_a03_b13_follows_228_eq_false ⟨t,ht⟩
  · exact case_a03_b14_follows_228_eq_false ⟨t,ht⟩
  · exact case_a03_b15_follows_228_eq_false ⟨t,ht⟩
  · exact case_a03_b16_follows_228_eq_false ⟨t,ht⟩
  · exact case_a03_b17_follows_228_eq_false ⟨t,ht⟩
  · exact case_a03_b18_follows_228_eq_false ⟨t,ht⟩

#print axioms fresh_row03_rejects

end NeutralNineBoundaryClock.EighteenLiteral
