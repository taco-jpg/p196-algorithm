import P196.Actual196NineNineElevenNineBitHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

example
    (t L z : Nat) (d : Nat → Nat) (hL : 5≤L) (hz : z<2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[9,9,11,9*z]) :
    z<2 ∧ 4≤t ∧ 5≤L ∧ ∃ (e : Nat → Nat) (K w : Nat),
      Canonical (orbit 196 (t-1)) e K ∧ K=L ∧ 5≤K ∧ t-1<t ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=0 ∧ w<2 ∧ w≤z ∧
      (z<2 ∧ 1-z<2 ∧
        z=DecimalDigits.carry (columnSum e K) 2 ∧
        1-z=DecimalDigits.carry (columnSum e K) (K-4) ∧
        DecimalDigits.carry (columnSum e K) 1=0 ∧
        DecimalDigits.carry (columnSum e K) 3=1 ∧
        DecimalDigits.carry (columnSum e K) (K-1)=1 ∧
        DecimalDigits.carry (columnSum e K) (K-2)=1 ∧
        DecimalDigits.carry (columnSum e K) (K-3)=1-z ∧
        SevenColumn.carry (columnSum e K 3) (1-z)=1-z) ∧
      wordPrefix (columnSum e K) 4=[4,9+5*z,15,9-5*w] ∧
      DecimalDigits.carry (columnSum e K) 4=1-w ∧
      9*z=SevenColumn.lowDigit (columnSum e K 3) 1+
        SevenColumn.lowDigit (columnSum e K 3) (1-z) := by
  exact Actual196NineNineElevenNineBitHistory.actual_nine_nine_eleven_nine_bit_history
    t L z d hL hz hd hp

#check Actual196NineNineElevenNineBitHistory.actual_nine_nine_eleven_nine_bit_history
#print axioms Actual196NineNineElevenNineBitHistory.actual_nine_nine_eleven_nine_bit_history

#check @Actual196NineNineElevenNineBitHistory.actual_nine_nine_eleven_nine_bit_history
