import P196.Actual196NongrowthAdjacency.ElevenSevenTwelveSelectedHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open P196.Actual196NongrowthAdjacency.ElevenSevenTwelveSelectedHistory

example
    (k W : Nat) (d : Nat → Nat) (hW : 6≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3=[11,7,12]) :
    ElevenSevenTwelveHistory k W d :=
  P196.Actual196NongrowthAdjacency.ElevenSevenTwelveSelectedHistory.actual196_eleven_seven_twelve_selected_history k W d hW hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.ElevenSevenTwelveSelectedHistory.actual196_eleven_seven_twelve_selected_history

example
    (k W : Nat) (d : Nat → Nat)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3 = [2,9,10]) :
    4 ≤ k ∧ 6 ≤ W ∧ 3 ≤ columnSum d W 3 ∧
    ∃ (p : Nat → Nat) (L : Nat),
      Canonical (orbit 196 (k-1)) p L ∧
      Admissible L (columnSum p L) ∧
      L+1 = W ∧ 5 ≤ L ∧ 3 ≤ k-1 ∧
      nextWidth (columnSum p L) L = W ∧
      (∀ i, i < W → nextColumns (columnSum p L) L i = columnSum d W i) ∧
      carry (columnSum p L) L = 1 ∧
      ∃ (b c e : Nat), b ≤ 1 ∧ c ≤ 1 ∧ e ≤ 1 ∧
        wordPrefix (columnSum p L) 3 = [11,7,3+9*b] ∧
        carry (columnSum p L) 0 = 0 ∧
        carry (columnSum p L) 1 = 1 ∧
        carry (columnSum p L) 2 = 0 ∧
        carry (columnSum p L) 3 = b ∧
        carry (columnSum p L) (L-1) = 0 ∧
        carry (columnSum p L) (L-2) = b ∧
        carry (columnSum p L) (L-3) = c ∧
        carry (columnSum p L) (L-4) = e ∧
        carry (columnSum p L) 4 = (columnSum p L 3+b)/10 ∧
        c = (columnSum p L 3+e)/10 ∧
        columnSum d W 3 =
          (columnSum p L 3+b)%10+(3+9*b+c)%10 ∧
        (W=6 → b=1 ∧ columnSum p L 3=7 ∧ c=0 ∧ columnSum d W 3=10) ∧
        b=1 ∧ 6≤L ∧ 7≤W ∧ wordPrefix (columnSum p L) 4=[11,7,12,0] ∧
        columnSum p L 3=0 ∧ c=0 ∧ columnSum d W 3=3 ∧
        ElevenSevenTwelveHistory (k-1) L p :=
  P196.Actual196NongrowthAdjacency.ElevenSevenTwelveSelectedHistory.actual196_two_nine_ten_deeper_history k W d hcanon hprefix

#print axioms P196.Actual196NongrowthAdjacency.ElevenSevenTwelveSelectedHistory.actual196_two_nine_ten_deeper_history

example (k W : Nat) (d : Nat → Nat) :
    ElevenSevenTwelveHistory k W d ↔
  columnSum d W 3=0 ∧ 8≤W ∧ 4≤k ∧
  ∃ (p : Nat → Nat) (L : Nat) (q : Nat → Nat) (R : Nat) (s : Nat → Nat) (J : Nat),
    SameNongrowingFourStep k W d p L [11,7,12,0] [5,13,15,9] ∧
    SameNongrowingFourStep (k-1) L p q R [5,13,15,9] [2,16,17,9] ∧
    SameNongrowingFourStep ((k-1)-1) R q s J [2,16,17,9] [1,8,8,9] := Iff.rfl

example (t L : Nat) (d e : Nat → Nat) (K : Nat) (p s : List Nat) :
    SameNongrowingFourStep t L d e K p s ↔
Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    wordPrefix (columnSum d L) 4 = p ∧
    wordPrefix (columnSum e K) 4 = s ∧
    NoOverflow p (wordPrefix (columnSum e K) 4) 0 0 := Iff.rfl
