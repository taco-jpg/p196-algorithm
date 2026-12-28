import P196.Direct196Nongrowth.SelectedSeedLiteralPrefix

open Lychrel196 DecimalDigits FoldedDecimal
open Audit295.Original24GlobalInterface
open P196.Direct196Nongrowth.SelectedSeedLiteralPrefix
set_option autoImplicit false

example (T : Nat) :
    SeedSelected T ↔ LiteralSelectedPrefix T := by
  exact P196.Direct196Nongrowth.SelectedSeedLiteralPrefix.seed_selected_iff_literal_prefix T

#print axioms P196.Direct196Nongrowth.SelectedSeedLiteralPrefix.seed_selected_iff_literal_prefix

example :
    UniversalSeedSupplierObligation ↔ LiteralPrefixSupplierObligation := by
  exact P196.Direct196Nongrowth.SelectedSeedLiteralPrefix.universal_seed_supplier_iff_literal_prefix

#print axioms P196.Direct196Nongrowth.SelectedSeedLiteralPrefix.universal_seed_supplier_iff_literal_prefix

