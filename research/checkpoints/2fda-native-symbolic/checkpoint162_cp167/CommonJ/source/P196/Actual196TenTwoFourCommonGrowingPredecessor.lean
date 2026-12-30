import P196.Actual196TenTwoFourCommonNongrowingCertificate
import P196.Actual196SourceNineE8HighFourthObstruction
import P196.Direct196Overflow.ZeroGapASecondActual

/-!
The certificate excludes the actual nongrowing source of the common
[10,2,4,4,9,8] row. The same genuine previous canonical row therefore has
global carry one. Its full map, width equality and strict earlier time are
retained; no original incoming-I or first-hit entrance is assumed.

The reflection and previous-column construction specializes the accepted
six-column framework in source 220947fe. The no-overflow membership call
uses the accepted nongrowing_prefix and PrefixInverse interfaces directly.
Those framework steps receive zero additional helper credit.
-/
namespace Actual196TenTwoFourCommonGrowingPredecessor

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn
open Actual196SourceNineE8HighFourthObstruction
open Actual196TenTwoFourCommonNongrowingCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem actual_five_one_two_two_four_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[5,1,2,2,4,14]) : False := by
  exact six_ancestor_dead_actual_impossible
    common_nongrowing_source_dead t L d hL hd hp

theorem actual_ten_two_four_four_nine_eight_growing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[10,2,4,4,9,8]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧ t-1<t ∧
      K+1=L ∧ nextWidth (columnSum e K) K=L ∧
      (∀ j, j<L → nextColumns (columnSum e K) K j=columnSum d L j) ∧
      DecimalDigits.carry (columnSum e K) K=1 := by
  let r := columnSum d L
  have har : Admissible L r := canonical_admissible _ _ _ hd
  have h0 := congrArg (fun z : List Nat => z.getD 0 0) hp
  have h5 := congrArg (fun z : List Nat => z.getD 5 0) hp
  change r 0=10 at h0
  change r 5=8 at h5
  have hL7 : 7≤L := by
    by_cases h7 : 7≤L
    · exact h7
    · exfalso
      have h6 : L=6 := by omega
      have hs := har.2.2.2.1 0 (by omega)
      rw [h6] at hs
      change r 0=r 5 at hs
      rw [h0,h5] at hs
      omega
  have ht := Actual196FourteenSourceEighteenZeroReturn.actual_width_four_positive
    t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ :=
    Direct196Overflow.ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have haq : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  change (∀ j, j<L → nextColumns q K j=r j) at hmap
  have hmax : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 6≤K := by omega
  have hcols : wordPrefix (nextColumns q K) 6=wordPrefix r 6 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
      [r 0,r 1,r 2,r 3,r 4,r 5]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega)]
  change wordPrefix r 6=[10,2,4,4,9,8] at hp
  have hnot : DecimalDigits.carry q K≠0 := by
    intro ho
    have hprefix : wordPrefix (nextColumns q K) 6=[10,2,4,4,9,8] :=
      hcols.trans hp
    have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
      q K 6 [10,2,4,4,9,8] haq hK ho hprefix
    have hmem := NoOverflow.mem_noOverflowPred hno
    rw [common_nongrowing_predecessors] at hmem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem
    exact actual_five_one_two_two_four_fourteen_impossible
      (t-1) K e hK he hmem
  have hbound := DecimalDigits.carry_bounded q K haq.2.2.1 K (Nat.le_refl K)
  have hone : DecimalDigits.carry q K=1 := by omega
  have hwidth : K+1=L := by
    simpa only [nextWidth,hone,Nat.one_ne_zero,if_false] using hw
  exact ⟨e,K,he,hK,by omega,hwidth,hw,hmap,hone⟩

#print axioms actual_five_one_two_two_four_fourteen_impossible
#print axioms actual_ten_two_four_four_nine_eight_growing_predecessor

end Actual196TenTwoFourCommonGrowingPredecessor
