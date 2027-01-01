import P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion
set_option autoImplicit false
set_option Elab.async false

macro "nineTwelveAuditCell[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[1,4,5,1]) :
    9≤columnSum d W 4 := by
  exact P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion.actual_one_four_five_one_fifth_ge_nine t W d room can word

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[2,8,10,2]) :
    columnSum d W 4=18 := by
  exact P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion.actual_two_eight_ten_two_fifth_eq_eighteen t W d room can word

example
    (t W : Nat) (d : Nat → Nat) (room : 5≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[4,17,0,6]) :
    16≤columnSum d W 4 := by
  exact P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion.actual_four_seventeen_zero_six_fifth_ge_sixteen t W d room can word

example
    (t W : Nat) (d : Nat → Nat)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[9,14,1,12]) : False := by
  exact P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion.actual_nine_fourteen_one_twelve_impossible t W d can word

example
    (t W a b : Nat) (d : Nat → Nat) (ha : a<2) (hb : b<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 4=[9,14,1+9*a,3+9*b]) :
    a=1 := by
  exact P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion.actual_nine_fourteen_selected_fourth_high_third t W a b d ha hb can word

example (x lo hi y a b : Nat) :
    nineTwelveAuditCell[NgCell] x lo hi y a b = (
  x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
  a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧
  y + 10 * (a + hi) = 2 * x + lo + b
    ) := rfl

#print axioms P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion.actual_one_four_five_one_fifth_ge_nine
#print axioms P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion.actual_two_eight_ten_two_fifth_eq_eighteen
#print axioms P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion.actual_four_seventeen_zero_six_fifth_ge_sixteen
#print axioms P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion.actual_nine_fourteen_one_twelve_impossible
#print axioms P196.Actual196NongrowthAdjacency.NineFourteenOneTwelveExclusion.actual_nine_fourteen_selected_fourth_high_third
