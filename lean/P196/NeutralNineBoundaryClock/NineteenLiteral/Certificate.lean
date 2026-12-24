import P196.NeutralNineBoundaryClock.NineteenLiteral.Case00
import P196.NeutralNineBoundaryClock.NineteenLiteral.Case01
import P196.NeutralNineBoundaryClock.NineteenLiteral.Case02
import P196.NeutralNineBoundaryClock.NineteenLiteral.Case03
import P196.NeutralNineBoundaryClock.NineteenLiteral.Case04
import P196.NeutralNineBoundaryClock.NineteenLiteral.Case05
import P196.NeutralNineBoundaryClock.NineteenLiteral.Case06
import P196.NeutralNineBoundaryClock.NineteenLiteral.Case07
import P196.NeutralNineBoundaryClock.NineteenLiteral.Case08
import P196.NeutralNineBoundaryClock.NineteenLiteral.Case09
import P196.NeutralNineBoundaryClock.NineteenLiteral.Case10
import P196.NeutralNineBoundaryClock.NineteenLiteral.Case11
import P196.NeutralNineBoundaryClock.NineteenLiteral.Case12
import P196.NeutralNineBoundaryClock.NineteenLiteral.Case13
import P196.NeutralNineBoundaryClock.NineteenLiteral.Case14
import P196.NeutralNineBoundaryClock.NineteenLiteral.Case15
import P196.NeutralNineBoundaryClock.NineteenLiteral.Case16
import P196.NeutralNineBoundaryClock.NineteenLiteral.Case17
import P196.NeutralNineBoundaryClock.NineteenLiteral.Case18

/-! Symbolic assembly of19 fixed-coefficient kernel certificates.
The complete original1444-start domain and horizon228 are unchanged.
Numerical proof work is confined to separate Case00..Case18 modules.
All files remain unaccepted until the complete native gate succeeds. -/
namespace NeutralNineBoundaryClock.NineteenLiteral

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem rejects_by_coefficient (x t : Nat)
    (hx : x < 19) (ht : t < 76) :
    originalFollows 228 t (x :: List.replicate 19 9) = false := by
  have hcases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 ∨ x = 16 ∨ x = 17 ∨ x = 18 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case00_follows_228_eq_false ⟨t,ht⟩
  · exact case01_follows_228_eq_false ⟨t,ht⟩
  · exact case02_follows_228_eq_false ⟨t,ht⟩
  · exact case03_follows_228_eq_false ⟨t,ht⟩
  · exact case04_follows_228_eq_false ⟨t,ht⟩
  · exact case05_follows_228_eq_false ⟨t,ht⟩
  · exact case06_follows_228_eq_false ⟨t,ht⟩
  · exact case07_follows_228_eq_false ⟨t,ht⟩
  · exact case08_follows_228_eq_false ⟨t,ht⟩
  · exact case09_follows_228_eq_false ⟨t,ht⟩
  · exact case10_follows_228_eq_false ⟨t,ht⟩
  · exact case11_follows_228_eq_false ⟨t,ht⟩
  · exact case12_follows_228_eq_false ⟨t,ht⟩
  · exact case13_follows_228_eq_false ⟨t,ht⟩
  · exact case14_follows_228_eq_false ⟨t,ht⟩
  · exact case15_follows_228_eq_false ⟨t,ht⟩
  · exact case16_follows_228_eq_false ⟨t,ht⟩
  · exact case17_follows_228_eq_false ⟨t,ht⟩
  · exact case18_follows_228_eq_false ⟨t,ht⟩

/-- Assemble all19 coefficient cases into the unchanged complete domain.
This proof does not repeat their trajectory decisions. -/
theorem survivors_eq_nil : survivors = [] := by
  unfold survivors
  apply List.filter_eq_nil_iff.mpr
  intro xt hstart hsurvive
  obtain ⟨x,hx,hrest⟩ := List.mem_flatMap.mp hstart
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hrest
  have hreject := rejects_by_coefficient x t
    (List.mem_range.mp hx) (List.mem_range.mp ht)
  change originalFollows 228 t (x :: List.replicate 19 9) = true at hsurvive
  rw [hreject] at hsurvive
  cases hsurvive

/-- Direct form of the certificate for the original accepted predicate. -/
theorem follows_228_eq_false (x t : Nat) (hx : x < 19) (ht : t < 76) :
    originalFollows 228 t (x :: List.replicate 19 9) = false :=
  rejects_of_survivors_nil survivors_eq_nil x t hx ht

#print axioms survivors_eq_nil
#print axioms follows_228_eq_false

end NeutralNineBoundaryClock.NineteenLiteral
