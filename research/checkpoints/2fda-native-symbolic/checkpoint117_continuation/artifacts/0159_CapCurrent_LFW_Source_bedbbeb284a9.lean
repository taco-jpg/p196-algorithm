import P196.Actual196BSecondNongrowingRootOneLowFifthHighPortSuffix
import P196.Actual196BSecondNongrowingRootOneLowFifthZeroWidth

/-!
The exact five-column word supplies its own minimum width. This wrapper
reuses the complete same-row suffix transport without changing any parent
source or rebuilding witnesses. The fourth port remains unconstrained
apart from its stated binary bound. Independent review and strict Lean
compilation remain pending.
-/
namespace Actual196BSecondNongrowingRootOneLowFifthZeroWidthTransport

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization SevenColumnProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem actual_five_one_sixteen_four_zero_two_ports_fixed
    (t L : Nat) (d : Nat → Nat)
    (ht : 15 ≤ t)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [5,1,16,4,0]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      K = L ∧ nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 5 = [2,10,17,11,9] ∧
      ∃ g H, Canonical (orbit 196 (t-2)) g H ∧
        H+1 = K ∧ nextWidth (columnSum g H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum g H) H i = columnSum e K i) ∧
        DecimalDigits.carry (columnSum g H) H = 1 ∧
        (∃ c4, c4 ≤ 1 ∧
          wordPrefix (columnSum g H) 5 = [11,8,18,2,7+9*c4]) ∧
        ∃ h N, Canonical (orbit 196 (t-3)) h N ∧
          N = H ∧ nextWidth (columnSum h N) N = H ∧
          (∀ i, i < H → nextColumns (columnSum h N) N i = columnSum g H i) ∧
          DecimalDigits.carry (columnSum h N) N = 0 := by
  have hL : 7 ≤ L :=
    Actual196BSecondNongrowingRootOneLowFifthZeroWidth.actual_five_one_sixteen_four_zero_width
      t L d hd hp
  exact Actual196BSecondNongrowingRootOneLowFifthHighPortSuffix.actual_five_one_sixteen_four_zero_two_ports_fixed
    t L d ht hL hd hp

#print axioms actual_five_one_sixteen_four_zero_two_ports_fixed

end Actual196BSecondNongrowingRootOneLowFifthZeroWidthTransport
