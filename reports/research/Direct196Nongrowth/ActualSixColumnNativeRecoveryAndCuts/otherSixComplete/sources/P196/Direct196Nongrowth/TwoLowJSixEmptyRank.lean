import P196.Direct196Nongrowth.TwoLowJSixPredecessors
import P196.Direct196Nongrowth.Actual196VariableWidthRank

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace Direct196Nongrowth.TwoLowJSixEmptyRank
open DecimalDigits FoldedDecimal Lychrel196 SevenColumnProjection
open SevenColumn SevenColumn.Certificate

def emptyTargets : List (List Nat) :=
  [[1, 3, 10, 13, 10, 16], [1, 3, 10, 13, 10, 17],
   [1, 3, 10, 13, 10, 18], [1, 3, 10, 13, 11, 17],
   [1, 3, 10, 13, 11, 18]]

def emptyTree : RankTree :=
  (RankTree.node (wordCode [1, 3, 10, 13, 10, 18]) [1, 3, 10, 13, 10, 18] 0 (RankTree.node (wordCode [1, 3, 10, 13, 10, 17]) [1, 3, 10, 13, 10, 17] 0 (RankTree.node (wordCode [1, 3, 10, 13, 10, 16]) [1, 3, 10, 13, 10, 16] 0 RankTree.empty RankTree.empty) RankTree.empty) (RankTree.node (wordCode [1, 3, 10, 13, 11, 18]) [1, 3, 10, 13, 11, 18] 0 (RankTree.node (wordCode [1, 3, 10, 13, 11, 17]) [1, 3, 10, 13, 11, 17] 0 RankTree.empty RankTree.empty) RankTree.empty))

theorem checked_empty_rows : CheckedRows emptyTree prefixPredecessors := by
  have h0 : prefixPredecessors [1, 3, 10, 13, 10, 16] = [] :=
    TwoLowJSixPredecessors.row_exact [1, 3, 10, 13, 10, 16] [] (by decide)
  have h1 : prefixPredecessors [1, 3, 10, 13, 10, 17] = [] :=
    TwoLowJSixPredecessors.row_exact [1, 3, 10, 13, 10, 17] [] (by decide)
  have h2 : prefixPredecessors [1, 3, 10, 13, 10, 18] = [] :=
    TwoLowJSixPredecessors.row_exact [1, 3, 10, 13, 10, 18] [] (by decide)
  have h3 : prefixPredecessors [1, 3, 10, 13, 11, 17] = [] :=
    TwoLowJSixPredecessors.row_exact [1, 3, 10, 13, 11, 17] [] (by decide)
  have h4 : prefixPredecessors [1, 3, 10, 13, 11, 18] = [] :=
    TwoLowJSixPredecessors.row_exact [1, 3, 10, 13, 11, 18] [] (by decide)
  simp [CheckedRows, emptyTree, RankTree.All, checkRow, h0, h1, h2, h3, h4]

theorem lookup_empty_zero (p : List Nat) (hp : p ∈ emptyTargets) :
    lookup emptyTree p = some 0 := by
  simp only [emptyTargets, List.mem_cons, List.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl <;> decide

theorem numeric196_not_empty_six
    (t : Nat) (ht : 51 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6 ∈ emptyTargets) : False := by
  have ht50 : 50 ≤ t := by omega
  have hRank := lookup_empty_zero (wordPrefix (columnSum d L) 6) hp
  have hBound :=
    Actual196VariableWidthRank.numeric196_time_le_rank emptyTree 6
      (by decide) (by decide) checked_empty_rows t ht50 d L hd 0 hRank
  omega

theorem numeric196_ten_sixth_upper
    (t : Nat) (ht : 51 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (v : Nat) (hv : v ≤ 18)
    (hp : wordPrefix (columnSum d L) 6 = [1, 3, 10, 13, 10, v]) :
    v ≤ 15 := by
  by_cases h : v ≤ 15
  · exact h
  · have hCases : v = 16 ∨ v = 17 ∨ v = 18 := by omega
    have hMember : wordPrefix (columnSum d L) 6 ∈ emptyTargets := by
      rw [hp]
      rcases hCases with rfl | rfl | rfl <;> decide
    exact False.elim (numeric196_not_empty_six t ht d L hd hMember)

theorem numeric196_eleven_sixth_upper
    (t : Nat) (ht : 51 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (v : Nat) (hv : v ≤ 18)
    (hp : wordPrefix (columnSum d L) 6 = [1, 3, 10, 13, 11, v]) :
    v ≤ 16 := by
  by_cases h : v ≤ 16
  · exact h
  · have hCases : v = 17 ∨ v = 18 := by omega
    have hMember : wordPrefix (columnSum d L) 6 ∈ emptyTargets := by
      rw [hp]
      rcases hCases with rfl | rfl <;> decide
    exact False.elim (numeric196_not_empty_six t ht d L hd hMember)

end Direct196Nongrowth.TwoLowJSixEmptyRank
