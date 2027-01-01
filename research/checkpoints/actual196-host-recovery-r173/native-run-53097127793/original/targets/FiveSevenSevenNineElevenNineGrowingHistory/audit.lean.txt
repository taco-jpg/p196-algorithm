import P196.Actual196NongrowthAdjacency.FiveSevenSevenNineElevenNineGrowingHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open P196.Actual196NongrowthAdjacency.FiveSevenSevenNineElevenNineGrowingHistory

set_option autoImplicit false
set_option Elab.async false

example
    (t W : Nat) (d : Nat → Nat) (room : 3≤W)
    (can : Canonical (orbit 196 t) d W)
    (word : wordPrefix (columnSum d W) 6=[5,7,7,9,11,9]) :
    GrowingHistory t W d :=
  actual_five_seven_seven_nine_eleven_nine_growing_history t W d room can word

example
    (t W : Nat) (d : Nat → Nat) (history : GrowingHistory t W d) :
    0<t ∧ 4≤W ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K+1=W ∧ 3≤K ∧
      nextWidth (columnSum e K) K=W ∧
      (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      columnSum e K 0=14 ∧
      OverflowTail [7,7] (segment (columnSum e K) 1 2) 14 1 1 :=
  growing_history_forget t W d history

example (t W : Nat) (d : Nat → Nat) :
    GrowingHistory t W d ↔ (
0<t ∧ 4≤W ∧
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
    K+1=W ∧ 3≤K ∧
    nextWidth (columnSum e K) K=W ∧
    (∀ i, i<W → nextColumns (columnSum e K) K i=columnSum d W i) ∧
    DecimalDigits.carry (columnSum e K) K=1 ∧
    columnSum e K 0=14 ∧
    OverflowTail [7,7] (segment (columnSum e K) 1 2) 14 1 1 ∧
    11≤K ∧ 12≤W ∧
    ∃ a b c u v w,
      a<2 ∧ b<2 ∧ c<2 ∧ u<2 ∧ v<2 ∧ w<2 ∧
      wordPrefix (columnSum e K) 6 =
        [14,2+9*a,5+9*b,4+9*c,7+9*u,2+9*v] ∧
      [DecimalDigits.carry (columnSum e K) 0,
       DecimalDigits.carry (columnSum e K) 1,
       DecimalDigits.carry (columnSum e K) 2,
       DecimalDigits.carry (columnSum e K) 3,
       DecimalDigits.carry (columnSum e K) 4,
       DecimalDigits.carry (columnSum e K) 5,
       DecimalDigits.carry (columnSum e K) 6] = [0,1,a,b,c,u,v] ∧
      [DecimalDigits.carry (columnSum e K) K,
       DecimalDigits.carry (columnSum e K) (K-1),
       DecimalDigits.carry (columnSum e K) (K-2),
       DecimalDigits.carry (columnSum e K) (K-3),
       DecimalDigits.carry (columnSum e K) (K-4),
       DecimalDigits.carry (columnSum e K) (K-5),
       DecimalDigits.carry (columnSum e K) (K-6)] = [1,a,b,c,u,v,w]
    ) := Iff.rfl

#print axioms actual_five_seven_seven_nine_eleven_nine_growing_history
#print axioms growing_history_forget
