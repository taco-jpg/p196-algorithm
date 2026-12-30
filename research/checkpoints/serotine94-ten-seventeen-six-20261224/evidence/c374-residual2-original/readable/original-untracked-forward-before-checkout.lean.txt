import P196.Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlder
import P196.Agent124ForwardInvariant.A124W3Final

/-!
SOURCE_ONLY_NOT_RUN.
Ten exact lookups in the existing accepted FwdW3 tree, with no new closure
computation. For a supplied older C1/E1 growing row that already satisfies
the explicit FwdW3 membership premise, its second entry is forced to13.
Actual membership at the required time remains a separate caller obligation.
-/
set_option autoImplicit false
set_option Elab.async false

open Lychrel196 DecimalDigits SevenColumn.Certificate Agent124.CodeCert
  Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlder

namespace Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlderForward

theorem checked_c_one_older_prefix_keys :
    lookupC Agent124.FwdW3.fset (wordCode [14, 13, 9]) = some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [14, 4, 4]) = none ∧
    lookupC Agent124.FwdW3.fset (wordCode [14, 4, 13]) = none ∧
    lookupC Agent124.FwdW3.fset (wordCode [14, 13, 4]) = some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [14, 13, 13]) = some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [5, 9, 3]) = some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [5, 9, 8]) = some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [2, 14, 11]) = some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [2, 9, 1]) = some 0 ∧
    lookupC Agent124.FwdW3.fset (wordCode [2, 9, 4]) = some 0 := by
  decide +kernel

theorem e_one_older_growing_second_forced
    (v u s : Nat → Nat) (LV LU LS D E : Nat)
    (data : COneOlderGrowingData v u s LV LU LS D E)
    (oneE : E = 1)
    (mem : Agent124.Forward.Mem Agent124.FwdW3.fset [v 0, v 1, v 2]) :
    v 1 = 13 := by
  rcases data with ⟨_whole, _haV, _vu, _growsV, _fitV, _fitU, _width,
    _lowOne, secondValue, _sameOne, bitTwo, bitThree, _bitFour,
    _zeroBranch, oneBranch⟩
  rcases oneBranch oneE with ⟨_oneF, _fourthU, prefixV, _fourthV, _ports⟩
  apply Classical.byContradiction
  intro notThirteen
  have secondFour : v 1 = 4 := by omega
  have firstValue : v 0 = 14 := prefixV.2.1
  have thirdChoices : v 2 = 4 ∨ v 2 = 13 := by
    have value := prefixV.2.2.2
    omega
  have empty : lookupC Agent124.FwdW3.fset (wordCode [v 0, v 1, v 2]) = none := by
    rcases thirdChoices with four | thirteen
    · simpa only [firstValue, secondFour, four] using
        checked_c_one_older_prefix_keys.2.1
    · simpa only [firstValue, secondFour, thirteen] using
        checked_c_one_older_prefix_keys.2.2.1
  unfold Agent124.Forward.Mem at mem
  rw [empty] at mem
  exact Bool.false_ne_true mem

end Direct196Nongrowth.FourteenEighteenNineSeventeenCOneOlderForward
