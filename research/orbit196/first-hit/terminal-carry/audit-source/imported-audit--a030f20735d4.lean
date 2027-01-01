import P196.Actual196FiveFourteenGrowingFifthPorts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FiveFourteenGrowingFifthPorts

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FiveFourteenGrowingFifthPorts.same_actual_five_fourteen_growing_fifth_ports
example
    (t L K : Nat) (d e : Nat → Nat)
    (hL : 6≤L)
    (he : Canonical (orbit 196 (t-1)) e K)
    (hw : nextWidth (columnSum e K) K=L)
    (hmap : ∀ i, i<L →
      nextColumns (columnSum e K) K i=columnSum d L i)
    (hg : DecimalDigits.carry (columnSum e K) K=1)
    (hp : wordPrefix (columnSum d L) 4=[5,14,9,9])
    (hB : 13≤columnSum d L 4) :
    5≤K ∧ K+1=L ∧
    wordPrefix (columnSum e K) 4=[14,18,0,18] ∧
    DecimalDigits.carry (columnSum e K) 5=
      DecimalDigits.carry (columnSum e K) (K-4) ∧
    ((DecimalDigits.carry (columnSum e K) (K-4)=0 ∧
       4≤columnSum e K 4 ∧ columnSum e K 4≤8 ∧
       columnSum d L 4=columnSum e K 4+9) ∨
     (DecimalDigits.carry (columnSum e K) (K-4)=1 ∧
       13≤columnSum e K 4 ∧ columnSum e K 4≤18 ∧
       columnSum d L 4=columnSum e K 4)) ∧
    (columnSum d L 4=18 →
      DecimalDigits.carry (columnSum e K) (K-4)=1) := by
  exact @Actual196FiveFourteenGrowingFifthPorts.same_actual_five_fourteen_growing_fifth_ports
    t L K d e hL he hw hmap hg hp hB
#print axioms Actual196FiveFourteenGrowingFifthPorts.same_actual_five_fourteen_growing_fifth_ports


#check @Actual196FiveFourteenGrowingFifthPorts.same_actual_five_fourteen_growing_fifth_ports
