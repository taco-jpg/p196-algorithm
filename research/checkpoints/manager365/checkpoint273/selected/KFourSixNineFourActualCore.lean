import P196.Direct196Nongrowth.Earlier000AOneOneOneBoundaryCuts

/-!
Thin contrapositive adapter to the shared actual [6,9,4] high-fourth
obstruction. The original eight inputs and public conclusion are unchanged.
The former independent source is retained as superseded source-only history.
The shared supplier and this adapter remain SOURCE_ONLY_UNCOMPILED.
-/
namespace Direct196Nongrowth.KFourSixNineFourActualCore

open Lychrel196 DecimalDigits SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false

theorem actual_six_nine_four_fourth_le_eleven
    (n K : Nat) (v : Nat → Nat)
    (hv : Canonical (orbit 196 n) v K) (hK : 7 ≤ K)
    (h0 : columnSum v K 0 = 6)
    (h1 : columnSum v K 1 = 9)
    (h2 : columnSum v K 2 = 4) :
    columnSum v K 3 ≤ 11 := by
  by_cases hBound : columnSum v K 3 ≤ 11
  · exact hBound
  · have hHigh : 12 ≤ columnSum v K 3 := by omega
    have hPrefix : wordPrefix (columnSum v K) 4 =
        [6, 9, 4, columnSum v K 3] := by
      change [columnSum v K 0, columnSum v K 1,
        columnSum v K 2, columnSum v K 3] =
        [6, 9, 4, columnSum v K 3]
      rw [h0, h1, h2]
    exact False.elim
      (P196.Direct196Nongrowth.Earlier000AOneOneOneBoundaryCuts.actual_six_nine_four_high_impossible
        n K (columnSum v K 3) v (by omega) hHigh hv hPrefix)

#print axioms actual_six_nine_four_fourth_le_eleven

end Direct196Nongrowth.KFourSixNineFourActualCore
