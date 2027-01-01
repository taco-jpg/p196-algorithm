import P196.Actual196NongrowthAdjacency.TenFourSixFourZeroSixthHistory

namespace P196.Actual196NongrowthAdjacency.TenFourSixFourZeroSixthHistory.Audit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection Direct196Overflow
open P196.Actual196NongrowthAdjacency.TenFourSixFourZeroSixthHistory
set_option autoImplicit false
set_option Elab.async false

example
    (t W u : Nat) (d : Nat → Nat) (room : 6≤W) (hu : u<2)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[10,4,6,4,4+9*u,0]) :
    ZeroSixthGrowingHistory t W u d := by
  exact actual_ten_four_six_four_zero_sixth_growing_history t W u d room hu can word

example (t W u : Nat) (d : Nat → Nat) :
    ZeroSixthGrowingHistory t W u d ↔
    (Canonical (orbit 196 t) d W ∧ 6≤W ∧ u<2 ∧
    wordPrefix (columnSum d W) 6=[10,4,6,4,4+9*u,0] ∧ 0<t ∧
    ∃ e K b n, Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ K+1=W ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧ b<2 ∧ n<2 ∧
      (u=1 → b=0) ∧
      wordPrefix (columnSum e K) 6=[9,14,10,3+9*b,10-u,9+u] ∧
      wordPrefix (DecimalDigits.carry (columnSum e K)) 7=[0,0,1,1,b,1-u,1] ∧
      wordPrefix (fun i => DecimalDigits.carry (columnSum e K) (K-i)) 7=
        [1,1,1,b,1,u,n] ∧
      (u=0 → n=0)) := by
  rfl

#print axioms P196.Actual196NongrowthAdjacency.TenFourSixFourZeroSixthHistory.actual_ten_four_six_four_zero_sixth_growing_history
end P196.Actual196NongrowthAdjacency.TenFourSixFourZeroSixthHistory.Audit
