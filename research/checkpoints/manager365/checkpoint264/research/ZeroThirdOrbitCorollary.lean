import P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceImpossibleActual

/-!
Direct canonical-orbit interface for the reviewed ancestry contradiction.
This avoids the large EarlierHighActual / FirstHit caller import cone.
It reuses one canonical predecessor from the existing accepted supplier.
SOURCE_ONLY_UNCOMPILED; all downstream ancestry dependencies must pass
their original native gates before this corollary can be admitted.
-/
namespace Direct196Nongrowth.KFourUnitFourZeroThirdOrbitCorollary

open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap
open Direct196Nongrowth.KFourUnitFourZeroThirdAncestryCore
open Direct196Nongrowth.KFourUnitFourZeroThirdSourceImpossibleActual

set_option autoImplicit false
set_option Elab.async false

/-- Every width-at-least-five canonical row of the actual decimal196
orbit with paired prefix6/9/0 has a nonzero reflected carry at cut3. -/
theorem actual_six_nine_zero_backcarry_ne_zero
    (n J : Nat) (v : Nat → Nat)
    (hv : Canonical (orbit 196 n) v J)
    (hJ : 5 ≤ J)
    (h0 : columnSum v J 0 = 6)
    (h1 : columnSum v J 1 = 9)
    (h2 : columnSum v J 2 = 0) :
    backCarry (columnSum v J) J 3 ≠ 0 := by
  intro hBack
  have hvTimed : Canonical (orbit 196 ((n + 10) - 10)) v J := by
    simpa using hv
  obtain ⟨_ht, u, hu, _hStep, hMap, hNG, hPorts⟩ :=
    actual_six_nine_zero_predecessor (n + 10) J v hvTimed hJ h0 h1 h2
  exact actual_six_nine_zero_source_impossible
    (n + 10) J u v hu hJ hMap hNG hPorts hBack

#print axioms actual_six_nine_zero_backcarry_ne_zero

end Direct196Nongrowth.KFourUnitFourZeroThirdOrbitCorollary
