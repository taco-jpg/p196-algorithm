import P196.Agent104P620Witness.FastInverse
import P196.Agent104P620Witness.PrefixCertificate
import P196.Agent104P620Witness.ActualPrefix
import P196.Actual196FourteenSourceEighteenZeroReturnStructure

/-!
The two actual six-column residuals left by a c=0 three-flat entrance.
A seven-node complete inverse certificate excludes final sixth0 or1.
All nodes fail the outer width-six reflected pair. The existing inverse,
rank-tree soundness, and actual projection are reused without new generic
credit. The sixth10 alternative remains open.
-/
namespace Actual196ElevenNineTenNineZeroSmallSixthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow SevenColumn SevenColumn.Certificate
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private def BreaksSixReflection (p : List Nat) : Prop :=
  p.getD 0 0 ≠ p.getD 5 0

private def ranks : RankTree :=
  (.node 53291722 [2,9,17,11,9,9] 1 (.node 50172316 [1,4,18,15,9,4] 0 (.node 50172221 [1,4,18,15,4,4] 0 .empty .empty) (.node 50172321 [1,4,18,15,9,9] 0 .empty .empty)) (.node 75527698 [11,9,10,9,0,0] 3 (.node 60703594 [5,9,15,4,0,0] 2 .empty .empty) (.node 75527699 [11,9,10,9,0,1] 3 .empty .empty)))

private theorem checked_fast : CheckedRows ranks fastPrefixPredecessors := by
  unfold CheckedRows
  decide +kernel

private theorem checked_original : CheckedRows ranks prefixPredecessors :=
  checkedRows_of_complete_enumeration checked_fast
    (fun _ _ h => fastPrefixPredecessors_mem_iff.mpr h)

private theorem breaks_reflection :
    ranks.All (fun p _ => BreaksSixReflection p) := by
  unfold BreaksSixReflection
  decide +kernel

private theorem actual_six_nonreflection_width
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 6≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=p)
    (hbad : BreaksSixReflection p) : 7≤L := by
  by_cases hlarge : 7≤L
  · exact hlarge
  · have hLeq : L=6 := by omega
    have ha := canonical_admissible _ _ _ hd
    have hs0 := ha.2.2.2.1 0 (by omega)
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hp
    have h5 := congrArg (fun s : List Nat => s.getD 5 0) hp
    change columnSum d L 0=p.getD 0 0 at h0
    change columnSum d L 5=p.getD 5 0 at h5
    have hi0 : L-1-0=5 := by omega
    rw [hi0,h0,h5] at hs0
    exact False.elim (hbad hs0)

private theorem actual_six_predecessor
    (t L : Nat) (d : Nat → Nat) (p : List Nat)
    (hL : 7≤L) (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=p) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ 6≤K ∧
      wordPrefix (columnSum e K) 6 ∈ prefixPredecessors p := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hw,hmap⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hw
  have hmax : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have hK : 6≤K := by omega
  have hcols : wordPrefix (nextColumns q K) 6=wordPrefix (columnSum d L) 6 := by
    change [nextColumns q K 0,nextColumns q K 1,nextColumns q K 2,
      nextColumns q K 3,nextColumns q K 4,nextColumns q K 5]=
      [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4,columnSum d L 5]
    rw [hmap 0 (by omega),hmap 1 (by omega),hmap 2 (by omega),
      hmap 3 (by omega),hmap 4 (by omega),hmap 5 (by omega)]
  have hmem := actual_mem_prefixPredecessors q K 6 ha (by decide) hK
  rw [hcols,hp] at hmem
  exact ⟨e,K,he,hK,hmem⟩

private theorem ranked_actual_impossible :
    ∀ (r : Nat) (p : List Nat), lookup ranks p=some r →
      ∀ (t L : Nat) (d : Nat → Nat), 6≤L →
        Canonical (orbit 196 t) d L →
        wordPrefix (columnSum d L) 6=p → False := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro p hr t L d hL hd hp
    have hbad : BreaksSixReflection p := lookup_all breaks_reflection hr
    have hL7 := actual_six_nonreflection_width t L d p hL hd hp hbad
    obtain ⟨e,K,he,hK,hmem⟩ := actual_six_predecessor t L d p hL7 hd hp
    obtain ⟨s,hs,hlt⟩ := checkedRows_closed checked_original hr hmem
    exact ih s hlt (wordPrefix (columnSum e K) 6) hs (t-1) K e hK he rfl

theorem actual_eleven_nine_ten_nine_zero_zero_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[11,9,10,9,0,0]) : False :=
  ranked_actual_impossible 3 [11,9,10,9,0,0] (by decide +kernel) t L d hL hd hp

theorem actual_eleven_nine_ten_nine_zero_one_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 6≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 6=[11,9,10,9,0,1]) : False :=
  ranked_actual_impossible 3 [11,9,10,9,0,1] (by decide +kernel) t L d hL hd hp

end Actual196ElevenNineTenNineZeroSmallSixthObstruction

#print axioms Actual196ElevenNineTenNineZeroSmallSixthObstruction.actual_eleven_nine_ten_nine_zero_zero_impossible
#print axioms Actual196ElevenNineTenNineZeroSmallSixthObstruction.actual_eleven_nine_ten_nine_zero_one_impossible
