import P196.Actual196NongrowthAdjacency.SelectedSevenBranchExclusion
import P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSixthBound

/-! SOURCE_ONLY_UNCOMPILED.
The surviving second-column bit in the actual Native145 terminal family is
zero. This uses original Native149 and the complete Seven branch exclusion;
no new predecessor, scalar inverse, or history predicate is introduced.
-/
namespace P196.Actual196NongrowthAdjacency.TenThreeTwelveNineTerminalSelection
open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnProjection
open P196.Actual196NongrowthAdjacency.SelectedSevenBranchExclusion
open P196.Actual196NongrowthAdjacency.TenTwelveTwelveNineThreeSixthBound
set_option autoImplicit false
set_option Elab.async false

theorem actual_terminal_second_bit_zero
    (t W b u v : Nat) (d : Nat → Nat) (room : 6≤W)
    (bBit : b≤1) (uBit : u≤1) (vBit : v≤1)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=
      [10,3+9*b,12,9,3,9-2*u+9*v]) : b=0 := by
  by_cases zero : b=0
  · exact zero
  · have one : b=1 := by omega
    have terminal := word
    rw [one] at terminal
    change wordPrefix (columnSum d W) 6=[10,12,12,9,3,9-2*u+9*v] at terminal
    have bound := actual_ten_twelve_twelve_nine_three_sixth_bound
      t W (9-2*u+9*v) d room can terminal
    have uOne : u=1 := by omega
    have vZero : v=0 := by omega
    have seven : wordPrefix (columnSum d W) 6=[10,12,12,9,3,7] := by
      simpa only [uOne,vZero] using terminal
    exact False.elim (actual_ten_twelve_twelve_nine_three_seven_impossible
      t W d room can seven)

#print axioms actual_terminal_second_bit_zero
end P196.Actual196NongrowthAdjacency.TenThreeTwelveNineTerminalSelection
