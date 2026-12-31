import P196.CapActualFifteenSevenSelectedAncestry
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open SevenColumn (NoOverflow OverflowTail)
open CapActualFifteenSevenSelectedAncestry

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @CapActualFifteenSevenSelectedAncestry.SelectedFifteenAncestry
example
    (t L z : Nat) (d : Nat → Nat) : Prop :=
  CapActualFifteenSevenSelectedAncestry.SelectedFifteenAncestry t L z d

#check @CapActualFifteenSevenSelectedAncestry.actual_fifteen_selected_ancestry
example
    (t L p q r z : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hp : p<2) (hq : q<2) (hr : r<2) (hz : z<2)
    (hd : Canonical (orbit 196 t) d L)
    (hprefix : wordPrefix (columnSum d L) 5=
      [15,7+9*p,2+9*q,6+9*r,2+9*z]) :
    p=0 ∧ q=0 ∧ r=0 ∧ SelectedFifteenAncestry t L z d :=
  CapActualFifteenSevenSelectedAncestry.actual_fifteen_selected_ancestry t L p q r z d hL hp hq hr hz hd hprefix
#print axioms CapActualFifteenSevenSelectedAncestry.actual_fifteen_selected_ancestry

#check @CapActualFifteenSevenSelectedAncestry.actual_four_ten_sixteen_seven_fifteen_selected_ancestry
example
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[4,10,16,7,15]) :
    ∃ e K f H g J p q r z,
      Canonical (orbit 196 (t-1)) e K ∧ 5≤K ∧ K+1=L ∧
      nextWidth (columnSum e K) K=L ∧
      (∀ i, i<L → nextColumns (columnSum e K) K i=columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K=1 ∧
      wordPrefix (columnSum e K) 4=[13,6,9,17] ∧
      Canonical (orbit 196 ((t-1)-1)) f H ∧ 5≤H ∧ H=K ∧
      nextWidth (columnSum f H) H=K ∧
      (∀ i, i<K → nextColumns (columnSum f H) H i=columnSum e K i) ∧
      DecimalDigits.carry (columnSum f H) H=0 ∧
      wordPrefix (columnSum f H) 4=[6,13,9,8] ∧
      wordPrefix (columnSum e K) 5=[13,6,9,17,16] ∧
      wordPrefix (columnSum f H) 5=[6,13,9,8,8] ∧
      Canonical (orbit 196 (((t-1)-1)-1)) g J ∧ 5≤J ∧ J+1=H ∧
      nextWidth (columnSum g J) J=H ∧
      (∀ i, i<H → nextColumns (columnSum g J) J i=columnSum f H i) ∧
      DecimalDigits.carry (columnSum g J) J=1 ∧
      p<2 ∧ q<2 ∧ r<2 ∧ z<2 ∧
      wordPrefix (columnSum g J) 5=
        [15,7+9*p,2+9*q,6+9*r,2+9*z] ∧ p=0 ∧ q=0 ∧ r=0 ∧
      SelectedFifteenAncestry (((t-1)-1)-1) J z g :=
  CapActualFifteenSevenSelectedAncestry.actual_four_ten_sixteen_seven_fifteen_selected_ancestry t L d hL hd hp
#print axioms CapActualFifteenSevenSelectedAncestry.actual_four_ten_sixteen_seven_fifteen_selected_ancestry


#check @CapActualFifteenSevenSelectedAncestry.actual_fifteen_selected_ancestry
#check @CapActualFifteenSevenSelectedAncestry.actual_four_ten_sixteen_seven_fifteen_selected_ancestry
