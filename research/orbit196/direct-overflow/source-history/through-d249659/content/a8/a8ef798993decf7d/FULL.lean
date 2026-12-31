import P196.Direct196Overflow.BFiveNineTenFifteenNineNineNeutralEliminated
open Direct196Overflow.BFiveNineTenFifteenNineNineNeutralEliminated
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open Agent107.FoldedTransducer
open _root_.Direct196Overflow.BFiveNineTenFifteenNineNineSeventhProjection
  (FiveNineTenFifteenNineNineSeventhProjectionAt
   actual_five_nine_ten_fifteen_nine_nine_seventh_projection)
open _root_.Direct196Overflow.BFiveNineTenFifteenNineNineSeventhLate
  (NeutralSeventhLateAt TwoFourteenFourteenSeventeenNineSeventhLateAt
   FiveNineTenFifteenNineNineSeventhLateAt
   five_nine_ten_fifteen_nine_nine_seventh_late_of_history)
open _root_.Direct196Overflow.BNeutralSevenRangeActualExclusion
  (actual_neutral_seven_range_impossible)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (t n : Nat) (d parentDigits currentDigits : Nat → Nat)
    (history : NeutralSeventhLateAt t n d parentDigits currentDigits) : False :=
  Direct196Overflow.BFiveNineTenFifteenNineNineNeutralEliminated.neutral_seventh_late_impossible t n d parentDigits currentDigits history

example
    (t n : Nat) (d : Nat → Nat)
    (history : FiveNineTenFifteenNineNineSeventhProjectionAt t n d) :
    FiveNineTenFifteenNineNineNeutralEliminatedAt t n d :=
  Direct196Overflow.BFiveNineTenFifteenNineNineNeutralEliminated.five_nine_ten_fifteen_nine_nine_neutral_eliminated_of_history t n d history

example
    (t n : Nat) (d : Nat → Nat) (room : 6≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 6=[5,9,10,15,9,9]) :
    FiveNineTenFifteenNineNineNeutralEliminatedAt t n d :=
  Direct196Overflow.BFiveNineTenFifteenNineNineNeutralEliminated.actual_five_nine_ten_fifteen_nine_nine_neutral_eliminated t n d room can head

example
    (t n c : Nat) (d currentDigits : Nat → Nat) :
    Direct196Overflow.BFiveNineTenFifteenNineNineNeutralEliminated.TwoFourteenFourteenSeventeenNineNeutralEliminatedAt t n c d currentDigits = (
c<2 ∧ Canonical (orbit 196 t) d n ∧
  wordPrefix (columnSum d n) 6=[2,14,14,17,9,4+5*c] ∧
  10≤n ∧ 2≤t ∧ ∃ e a b,
    Canonical (orbit 196 (t-1)) e n ∧
    Admissible n (columnSum e n) ∧ a<2 ∧ b<2 ∧
    nextWidth (columnSum e n) n=n ∧
    (∀ i,i<n → nextColumns (columnSum e n) n i=columnSum d n i) ∧
    carry (columnSum e n) n=0 ∧
    SevenColumn.NoOverflow [2,14,14,17,9,4+5*c]
      (wordPrefix (columnSum e n) 6) 0 0 ∧
    wordPrefix (columnSum e n) 5=[1,7,7,8,9+5*a] ∧
    carry (columnSum e n) 1=0 ∧ carry (columnSum e n) 2=0 ∧
    carry (columnSum e n) 3=0 ∧ carry (columnSum e n) 4=0 ∧
    carry (columnSum e n) 5=a ∧ carry (columnSum e n) 6=b ∧
    carry (columnSum e n) (n-1)=0 ∧ carry (columnSum e n) (n-2)=0 ∧
    carry (columnSum e n) (n-3)=0 ∧ carry (columnSum e n) (n-4)=1 ∧
    carry (columnSum e n) (n-5)=1 ∧
    actualState n (columnSum e n) 1=⟨0,0,0,-1,true⟩ ∧
    actualState n (columnSum e n) 2=⟨0,0,0,-1,true⟩ ∧
    actualState n (columnSum e n) 3=⟨0,0,0,-1,true⟩ ∧
    actualState n (columnSum e n) 4=⟨0,0,1,-1,true⟩ ∧
    actualState n (columnSum e n) 5=⟨0,a,1,-1,true⟩ ∧
    ((c=0 ∧ wordPrefix (columnSum e n) 6=[1,7,7,8,9+5*a,12-a] ∧
        b=1 ∧ carry (columnSum e n) (n-6)=a ∧
        actualState n (columnSum e n) 6=⟨0,1,a,-1,true⟩) ∨
     (c=1 ∧ wordPrefix (columnSum e n) 6=[1,7,7,8,9+5*a,9+5*b] ∧
        a≤b ∧ carry (columnSum e n) (n-6)=1-a ∧
        actualState n (columnSum e n) 6=⟨0,b,1-a,-1,true⟩))
    ∧ (c=0 → a=0 → NeutralSeventhLateAt (t-1) n e d currentDigits)
    ∧ 1≤c+a
    ∧ (c=0 → a=1)) := rfl

example
    (t n : Nat) (d : Nat → Nat) :
    Direct196Overflow.BFiveNineTenFifteenNineNineNeutralEliminated.FiveNineTenFifteenNineNineNeutralEliminatedAt t n d = (
12≤n ∧ ∃ e c, Canonical (orbit 196 (t-1)) e n ∧
      Admissible n (columnSum e n) ∧ c<2 ∧
      nextWidth (columnSum e n) n=n ∧
      (∀ i,i<n → nextColumns (columnSum e n) n i=columnSum d n i) ∧
      carry (columnSum e n) n=0 ∧
      wordPrefix (columnSum e n) 6=[2,14,14,17,9,4+5*c] ∧
      carry (columnSum e n) 1=0 ∧ carry (columnSum e n) 2=1 ∧
      carry (columnSum e n) 3=1 ∧ carry (columnSum e n) 4=1 ∧
      carry (columnSum e n) 5=1 ∧ carry (columnSum e n) 6=c ∧
      carry (columnSum e n) (n-1)=1 ∧ carry (columnSum e n) (n-2)=1 ∧
      carry (columnSum e n) (n-3)=1 ∧ carry (columnSum e n) (n-4)=0 ∧
      carry (columnSum e n) (n-5)=0 ∧ carry (columnSum e n) (n-6)=0
      ∧ TwoFourteenFourteenSeventeenNineNeutralEliminatedAt (t-1) n c e d) := rfl

#print axioms Direct196Overflow.BFiveNineTenFifteenNineNineNeutralEliminated.neutral_seventh_late_impossible
#print axioms Direct196Overflow.BFiveNineTenFifteenNineNineNeutralEliminated.five_nine_ten_fifteen_nine_nine_neutral_eliminated_of_history
#print axioms Direct196Overflow.BFiveNineTenFifteenNineNineNeutralEliminated.actual_five_nine_ten_fifteen_nine_nine_neutral_eliminated
