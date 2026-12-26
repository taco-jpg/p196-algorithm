import P196.Actual196A11ReturnEleven
import P196.Actual196A11SixNines

/-! The long A11 first-hit frontier is excluded on the late actual orbit.
The width assumption is the existing A11 frontier; no extra coefficient
or centre hypothesis is imposed. -/

namespace Actual196A11Exclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow

set_option autoImplicit false
set_option Elab.async false

theorem actual_A11_long_gap_impossible (t L m : Nat) (d : Nat → Nat)
    (ht : 117 ≤ t) (hm : 4 ≤ m) (hwide : 2*m+10 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) (m+5) = ZeroGapA.target m 11) : False := by
  obtain ⟨h,hh,hhead,hnines,hreturn⟩ :=
    Actual196A11ReturnEleven.actual_A11_earlier_eleven t L m d
      (by omega) (by omega) hwide hcan hp
  have htail : columnSum h (L-2) 7=9 ∨ columnSum h (L-2) 7=11 := by
    by_cases hm4 : m=4
    · right
      simpa only [hm4,Nat.reduceAdd] using hreturn
    · exact Or.inl (hnines 7 (by decide) (by omega))
  exact Actual196A11SixNines.actual_six_nines_nine_or_eleven_impossible
    (t-4) (L-2) h (by omega) (by omega) hh hhead
    (fun i hi hj => hnines i hi (by omega)) htail

#print axioms actual_A11_long_gap_impossible
end Actual196A11Exclusion
