import P196.Direct196Nongrowth.SelectedSeedReturnBinding

/-!
SOURCE_ONLY_UNCOMPILED.
Construct only the original24 input record from an explicit current canonical
row and its exact five-coefficient prefix. The five earlier witnesses are
canonical representations of the literal actual196 times tau-5 through tau-1.
The supplied current digit function, width and r are retained definitionally.
-/
set_option autoImplicit false
set_option Elab.async false
namespace P196.Direct196Nongrowth.Original24FromCurrentPrefix
open Lychrel196 DecimalDigits FoldedDecimal
open Audit295.Original24GlobalInterface

theorem original24_inputs_of_current_prefix
    (tau L r : Nat) (d : Nat → Nat)
    (hd : Canonical (orbit 196 tau) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0, columnSum d L 1, columnSum d L 2,
      columnSum d L 3, columnSum d L 4] = [1,7,15,11,r]) :
    ∃ q : Original24Inputs tau, q.d = d ∧ q.L = L ∧ q.r = r := by
  obtain ⟨c, C, hc⟩ := DecimalDigits.canonical_exists
    (orbit 196 (tau - 5))
    (DecimalDigits.orbit_positive 196 (by decide) (tau - 5))
  obtain ⟨b, B, hb⟩ := DecimalDigits.canonical_exists
    (orbit 196 (tau - 4))
    (DecimalDigits.orbit_positive 196 (by decide) (tau - 4))
  obtain ⟨f, U, hf⟩ := DecimalDigits.canonical_exists
    (orbit 196 (tau - 3))
    (DecimalDigits.orbit_positive 196 (by decide) (tau - 3))
  obtain ⟨a, V, ha⟩ := DecimalDigits.canonical_exists
    (orbit 196 (tau - 2))
    (DecimalDigits.orbit_positive 196 (by decide) (tau - 2))
  obtain ⟨e, W, he⟩ := DecimalDigits.canonical_exists
    (orbit 196 (tau - 1))
    (DecimalDigits.orbit_positive 196 (by decide) (tau - 1))
  let q : Original24Inputs tau := {
    c := c, b := b, f := f, a := a, e := e, d := d
    C := C, B := B, U := U, V := V, W := W, L := L, r := r
    hc := hc, hb := hb, hf := hf, ha := ha, he := he, hd := hd
    hL := hL, hr0 := hr0, hr1 := hr1, hcurrent := hcurrent
  }
  exact ⟨q, rfl, rfl, rfl⟩

#print axioms original24_inputs_of_current_prefix
end P196.Direct196Nongrowth.Original24FromCurrentPrefix
