import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Direct196Overflow.ZeroGapASecondActual

/-!
Thirteen new eight-column rows from the first-growing j0 coupling have no
local predecessor. The complete literal rows are retained in data5ec82e71;
the other twenty-three roots remain open. No lost seven-column study is used.
The actual-width step derives width at least nine by reflection, then uses
the genuine preceding actual row and the exact complete inverse interface.
-/
namespace Actual196C2BOneJZeroFirstGrowingLowEighth

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem low_eighth_no_predecessor
    (x y : Nat)
    (hxy : (x=16 ∧ y≤4) ∨ (x=17 ∧ y≤7)) :
    prefixPredecessors [1,3,6,8,13,17,x,y]=[] := by
  rcases hxy with ⟨rfl,hy⟩ | ⟨rfl,hy⟩
  · have hcases : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · have hcases : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 ∨ y=6 ∨ y=7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide +kernel

theorem actual_one_three_six_eight_thirteen_seventeen_low_eighth_impossible
    (t L x y : Nat) (d : Nat → Nat)
    (hL : 8≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 8=[1,3,6,8,13,17,x,y])
    (hxy : (x=16 ∧ y≤4) ∨ (x=17 ∧ y≤7)) : False := by
  let q := columnSum d L
  have ha : Admissible L q := canonical_admissible _ _ _ hd
  have h1 := congrArg (fun p : List Nat => p.getD 1 0) hp
  have h6 := congrArg (fun p : List Nat => p.getD 6 0) hp
  change q 1=3 at h1
  change q 6=x at h6
  have hL9 : 9≤L := by
    by_cases h9 : 9≤L
    · exact h9
    · exfalso
      have h8 : L=8 := by omega
      have hs := ha.2.2.2.1 1 (by omega)
      rw [h8] at hs
      simp only [Nat.reduceSub] at hs
      rw [h1,h6] at hs
      omega
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let r := columnSum e K
  have har : Admissible K r := canonical_admissible _ _ _ he
  change nextWidth r K=L at hw
  change (∀ j, j<L → nextColumns r K j=q j) at hmap
  have hmax : nextWidth r K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 8≤K := by omega
  have hcols : wordPrefix (nextColumns r K) 8=wordPrefix q 8 := by
    change [nextColumns r K 0,nextColumns r K 1,nextColumns r K 2,
      nextColumns r K 3,nextColumns r K 4,nextColumns r K 5,
      nextColumns r K 6,nextColumns r K 7]=
      [q 0,q 1,q 2,q 3,q 4,q 5,q 6,q 7]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega),
      hmap 6 (by omega),hmap 7 (by omega)]
  have hmem := actual_mem_prefixPredecessors r K 8 har (by decide) hK
  change wordPrefix q 8=[1,3,6,8,13,17,x,y] at hp
  rw [hcols,hp,low_eighth_no_predecessor x y hxy] at hmem
  simp at hmem

#print axioms actual_one_three_six_eight_thirteen_seventeen_low_eighth_impossible

end Actual196C2BOneJZeroFirstGrowingLowEighth
