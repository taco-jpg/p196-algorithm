import P196.Actual196NongrowthAdjacency.TenFourteenSevenNineNineHighSixthExclusion

namespace P196.Actual196NongrowthAdjacency.TenFourteenSevenNineNineHighSixthExclusion.ImportedAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open Actual196TwoFourteenOuterOneZero
open P196.Actual196NongrowthAdjacency.TenFourteenSevenNineNineHighSixthExclusion
set_option autoImplicit false
set_option Elab.async false

macro "auditBoundaryHighTen[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

example
    (t W b V : Nat) (d : Nat → Nat)
    (room : 7≤W) (bbit : b<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[5,7,3,9,9+5*b,V]) :
    V≤11+5*b := by
  exact P196.Actual196NongrowthAdjacency.TenFourteenSevenNineNineHighSixthExclusion.actual_five_seven_three_nine_fifth_sixth_upper_bound t W b V d room bbit can word

example
    (t W z : Nat) (d : Nat → Nat)
    (room : 6≤W) (zbit : z<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,14,7,9,9,16+z]) : False := by
  exact P196.Actual196NongrowthAdjacency.TenFourteenSevenNineNineHighSixthExclusion.actual_ten_fourteen_seven_nine_nine_high_sixth_impossible t W z d room zbit can word

example
    (q : Nat → Nat) (K l1 l2 l3 l4 r1 r2 r3 r4 : Nat) :
    (NineSixteenContinuationPorts q K l1 l2 l3 l4 r1 r2 r3 r4) ↔ (
DecimalDigits.carry q 1 = l1 ∧
    DecimalDigits.carry q 2 = l2 ∧
    DecimalDigits.carry q 3 = l3 ∧
    DecimalDigits.carry q 4 = l4 ∧
    DecimalDigits.carry q (K-1) = r1 ∧
    DecimalDigits.carry q (K-2) = r2 ∧
    DecimalDigits.carry q (K-3) = r3 ∧
    DecimalDigits.carry q (K-4) = r4 ∧
    SevenColumn.carry (q 3) r4 = r3
    ) := by
  rfl

example (x lo hi y a b : Nat) :
    (auditBoundaryHighTen[NgCell] x lo hi y a b) ↔ (
x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧
  a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧
  y + 10 * (a + hi) = 2 * x + lo + b
    ) := by
  rfl

#check NineSixteenContinuationPorts
#check auditBoundaryHighTen[NgCell]
#print axioms P196.Actual196NongrowthAdjacency.TenFourteenSevenNineNineHighSixthExclusion.actual_five_seven_three_nine_fifth_sixth_upper_bound
#print axioms P196.Actual196NongrowthAdjacency.TenFourteenSevenNineNineHighSixthExclusion.actual_ten_fourteen_seven_nine_nine_high_sixth_impossible
end P196.Actual196NongrowthAdjacency.TenFourteenSevenNineNineHighSixthExclusion.ImportedAudit
