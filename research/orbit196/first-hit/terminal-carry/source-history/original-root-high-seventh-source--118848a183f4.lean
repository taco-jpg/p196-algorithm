import P196.Agent104P620Witness.FastInverse
import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196FourteenSourceEighteenZeroReturnStructure

/-! The original seventh-column continuation reaches these three prefixes.
The complete accepted inverse checks both carry modes. The first prefix has
no positive-head predecessor; each of the other two has exactly that prefix
as predecessor. Reflection supplies the width needed for the SAME actual
predecessor projection. No earlier FirstHit or global conclusion is assumed. -/
namespace Actual196TwoTwoOneZeroTenOneHighSeventhObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem actual_seven_nonreflection_width
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=p)
    (hbad : p.getD 0 0≠p.getD 6 0) : 8≤L := by
  by_cases hwide : 8≤L
  · exact hwide
  · have hL7 : L=7 := by omega
    have ha := canonical_admissible _ _ _ hd
    have href := ha.2.2.2.1 0 (by omega)
    have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
    have h6 := congrArg (fun xs : List Nat => xs.getD 6 0) hp
    change columnSum d L 0=p.getD 0 0 at h0
    change columnSum d L 6=p.getD 6 0 at h6
    have hi : L-1-0=6 := by omega
    rw [hi,h0,h6] at href
    exact False.elim (hbad href)

private theorem same_actual_seven_predecessor
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 8≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=p) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 7≤K ∧
      wordPrefix (columnSum e K) 7 ∈ fastPrefixPredecessors p := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have hK : 7≤K := by omega
  have hcols : wordPrefix (nextColumns q K) 7=wordPrefix (columnSum d L) 7 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5,nextColumns q K 6]=
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5,columnSum d L 6]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega),hmap 6 (by omega)]
  have hm := actual_mem_prefixPredecessors q K 7 ha (by decide) hK
  rw [hcols,hp] at hm
  exact ⟨e,K,he,hK,fastPrefixPredecessors_mem_iff.mpr hm⟩

theorem actual_one_one_zero_ten_four_ten_seventeen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[1,1,0,10,4,10,17]) : False := by
  have hL8 := actual_seven_nonreflection_width t L d _ hL hd hp (by decide +kernel)
  obtain ⟨e,K,_he,_hK,hm⟩ :=
    same_actual_seven_predecessor t L d _ hL8 hd hp
  have hempty : fastPrefixPredecessors [1,1,0,10,4,10,17]=[] := by
    decide +kernel
  rw [hempty] at hm
  cases hm

theorem actual_two_two_one_zero_ten_one_high_seventh_impossible
    (t L W : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hW : W=15 ∨ W=16)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[2,2,1,0,10,1,W]) : False := by
  have hbad : ([2,2,1,0,10,1,W] : List Nat).getD 0 0≠
      ([2,2,1,0,10,1,W] : List Nat).getD 6 0 := by
    change 2≠W
    omega
  have hL8 := actual_seven_nonreflection_width t L d _ hL hd hp hbad
  obtain ⟨e,K,he,hK,hm⟩ :=
    same_actual_seven_predecessor t L d _ hL8 hd hp
  have hrows : fastPrefixPredecessors [2,2,1,0,10,1,W]=
      [[1,1,0,10,4,10,17]] := by
    rcases hW with rfl | rfl <;> decide +kernel
  rw [hrows] at hm
  exact actual_one_one_zero_ten_four_ten_seventeen_impossible
    (t-1) K e hK he (List.mem_singleton.mp hm)

end Actual196TwoTwoOneZeroTenOneHighSeventhObstruction

#print axioms Actual196TwoTwoOneZeroTenOneHighSeventhObstruction.actual_one_one_zero_ten_four_ten_seventeen_impossible
#print axioms Actual196TwoTwoOneZeroTenOneHighSeventhObstruction.actual_two_two_one_zero_ten_one_high_seventh_impossible
