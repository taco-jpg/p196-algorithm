import P196.Direct196Nongrowth.SelectedSeedReturnBinding

/-! SOURCE_ONLY_UNCOMPILED. This reduces the selected seed domain to its literal earlier prefix. It does not supply that prefix from a global first hit. -/
namespace P196.Direct196Nongrowth.SelectedSeedLiteralPrefix

open Lychrel196 DecimalDigits FoldedDecimal
open Audit295.Original24GlobalInterface
set_option autoImplicit false
set_option Elab.async false

/-- The exact literal prefix carried by the selected original24 seed.
All times retain the original tau=T-6 form. -/
def LiteralSelectedPrefix (T : Nat) : Prop :=
  ∃ (d : Digits) (L r : Nat),
    Canonical (orbit 196 (T - 6)) d L ∧
    6 ≤ L ∧ 5 ≤ r ∧ r ≤ 8 ∧
    [columnSum d L 0, columnSum d L 1, columnSum d L 2,
      columnSum d L 3, columnSum d L 4] = [1,7,15,11,r]

/-- This obligation is equivalent to the existing universal seed supplier.
Neither obligation is asserted to hold. -/
def LiteralPrefixSupplierObligation : Prop :=
  ∀ (T ell W : Nat) (D E G : Digits),
    CommonFrame T ell D → K3NotNine T ell W D E G →
      LiteralSelectedPrefix T

theorem seed_selected_iff_literal_prefix (T : Nat) :
    SeedSelected T ↔ LiteralSelectedPrefix T := by
  constructor
  · intro hs
    rcases hs with ⟨q⟩
    exact ⟨q.d,q.L,q.r,q.hd,q.hL,q.hr0,q.hr1,q.hcurrent⟩
  · intro hp
    rcases hp with ⟨d,L,r,hd,hL,hr0,hr1,hcurrent⟩
    obtain ⟨c,C,hc⟩ := canonical_exists
      (orbit 196 ((T - 6) - 5)) (orbit_positive 196 (by decide) ((T - 6) - 5))
    obtain ⟨b,B,hb⟩ := canonical_exists
      (orbit 196 ((T - 6) - 4)) (orbit_positive 196 (by decide) ((T - 6) - 4))
    obtain ⟨f,U,hf⟩ := canonical_exists
      (orbit 196 ((T - 6) - 3)) (orbit_positive 196 (by decide) ((T - 6) - 3))
    obtain ⟨a,V,ha⟩ := canonical_exists
      (orbit 196 ((T - 6) - 2)) (orbit_positive 196 (by decide) ((T - 6) - 2))
    obtain ⟨e,W,he⟩ := canonical_exists
      (orbit 196 ((T - 6) - 1)) (orbit_positive 196 (by decide) ((T - 6) - 1))
    exact ⟨{
      c := c, b := b, f := f, a := a, e := e, d := d,
      C := C, B := B, U := U, V := V, W := W, L := L, r := r,
      hc := hc, hb := hb, hf := hf, ha := ha, he := he, hd := hd,
      hL := hL, hr0 := hr0, hr1 := hr1, hcurrent := hcurrent }⟩

theorem universal_seed_supplier_iff_literal_prefix :
    UniversalSeedSupplierObligation ↔ LiteralPrefixSupplierObligation := by
  constructor
  · intro h T ell W D E G hCommon hK3
    exact (seed_selected_iff_literal_prefix T).mp
      (h T ell W D E G hCommon hK3)
  · intro h T ell W D E G hCommon hK3
    exact (seed_selected_iff_literal_prefix T).mpr
      (h T ell W D E G hCommon hK3)

#print axioms seed_selected_iff_literal_prefix
#print axioms universal_seed_supplier_iff_literal_prefix
end P196.Direct196Nongrowth.SelectedSeedLiteralPrefix
