import P196.Actual196NongrowthAdjacency.OneZeroFifthExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196FiveFamilyFinalF Actual196TwoFourteenOuterOneZero
open Actual196TwoFourteenOuterAncestry Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.OneZeroFifthExclusion
set_option autoImplicit false

example
    (t L b c : Nat) (d : Nat → Nat)
    (history : TwelveEighteenFixedSourceAncestryHistory t L b c d) :
    TwelveEighteenFixedSourceAncestryHistory t L b c d ∧ columnSum d L 4=0 :=
  fixed_source_ancestry_fifth_zero t L b c d history

#print axioms fixed_source_ancestry_fifth_zero

example
    (t L b c : Nat) (d : Nat → Nat)
    (hL : 5≤L) (hb : b<2) (hc : c<2)
    (can : Canonical (orbit 196 t) d L)
    (word : wordPrefix (columnSum d L) 4=[12,18,7+9*b,1+9*c]) :
    b=0 ∧ c=0 ∧ wordPrefix (columnSum d L) 5=[12,18,7,1,0] :=
  actual_twelve_eighteen_seven_plus_fifth_zero t L b c d hL hb hc can word

#print axioms actual_twelve_eighteen_seven_plus_fifth_zero

example
    (t L : Nat) (d e1 e2 e3 e4 e5 e6 e7 : Nat → Nat)
    (J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 : Nat)
    (history : SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7
      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7)
    (hpone : p=1) (hzzero : z=0) (hrone : r=1) : False :=
  seven_step_one_zero_impossible t L d e1 e2 e3 e4 e5 e6 e7 J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7 history hpone hzzero hrone

#print axioms seven_step_one_zero_impossible
