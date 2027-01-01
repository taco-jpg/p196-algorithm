import P196.Agent104P620Witness.FastInverse
import P196.Agent104P620Witness.PrefixCertificate
import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196FourteenSourceEighteenZeroReturnStructure

/-! One original-T c0/v0 seventh-column residual. The two actual-seven helpers
are reused verbatim from the reviewed high-seventh core, with no novelty credit.
The existing rank certificate framework is reused; the seven literal rows are new. -/
namespace Actual196NineTenNineNineFourTenZeroObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn SevenColumn.Certificate
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def ranks : RankTree :=
  (.node 1006872715 [2,7,12,1,16,1,15] 1 (.node 950433958 [1,3,16,0,8,0,17] 0 (.node 950276844 [1,3,14,15,9,15,14] 0 .empty .empty) (.node 1006551628 [2,7,9,12,0,12,9] 1 .empty .empty)) (.node 1120397890 [4,15,9,4,2,5,0] 2 (.node 1119749886 [4,15,4,4,12,4,10] 2 .empty .empty) (.node 1343281912 [9,10,9,9,4,10,0] 3 .empty .empty)))

private theorem checked_fast : CheckedRows ranks fastPrefixPredecessors := by
  unfold CheckedRows
  decide +kernel

private theorem breaks_reflection :
    ranks.All (fun p _ => p.getD 0 0≠p.getD 6 0) := by
  decide +kernel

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

private theorem ranked_actual_impossible :
    ∀ (r : Nat) (p : List Nat), lookup ranks p=some r →
      ∀ (t L : Nat) (d : Nat → Nat), 7≤L →
        Canonical (orbit 196 t) d L →
        wordPrefix (columnSum d L) 7=p → False := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro p hr t L d hL hd hp
    have hbad : p.getD 0 0≠p.getD 6 0 := lookup_all breaks_reflection hr
    have hL8 := actual_seven_nonreflection_width t L d p hL hd hp hbad
    obtain ⟨e,K,he,hK,hmem⟩ := same_actual_seven_predecessor t L d p hL8 hd hp
    obtain ⟨s,hs,hlt⟩ := checkedRows_closed checked_fast hr hmem
    exact ih s hlt (wordPrefix (columnSum e K) 7) hs (t-1) K e hK he rfl

theorem actual_nine_ten_nine_nine_four_ten_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[9,10,9,9,4,10,0]) : False :=
  ranked_actual_impossible 3 [9,10,9,9,4,10,0] (by decide +kernel) t L d hL hd hp

end Actual196NineTenNineNineFourTenZeroObstruction

#print axioms Actual196NineTenNineNineFourTenZeroObstruction.actual_nine_ten_nine_nine_four_ten_zero_impossible
