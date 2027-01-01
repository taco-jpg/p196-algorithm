import Lean
import P196.Direct196Overflow.ActualPrefixFromTwo
import P196.Actual196TwoTwoOneZeroTenOneHighSeventhObstruction

/-! Four actual seven-column exclusions selected from Root's saved graph.
The18 rank rows are immutable supplied data. Their terminal leaves use only
the four exact three-column exclusions. The full accepted fast inverse
validates every row; no new inverse generator or80-row leaf table is used.
The clock2 invariant is imported unchanged. Actual width7 forces clock>=7,
so the seed argument covers every possible actual time without an early-time
computation or an additional entrance hypothesis. No original Nine root or
full actual196 family is declared impossible. -/
namespace Actual196EighteenTenEightOneThreeFifteenCuts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection SevenColumn SevenColumn.Certificate
open SevenColumnKernel.PalindromeBridge Agent124.CodeCert Agent124.Forward

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "fourCutPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoTwoOneZeroTenOneHighSeventhObstruction
    (`Actual196TwoTwoOneZeroTenOneHighSeventhObstruction ++ n.getId)))

private def badThree : List (List Nat) :=
  [[11,4,1],[11,4,10],[11,13,1],[11,13,10]]

private theorem checked_bad_three :
    badThree.all (fun p =>
      decide (lookupC Agent124.FwdW3.fset (wordCode p)=none))=true := by
  decide +kernel

private theorem actual_bad_three_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3∈badThree) : False := by
  obtain ⟨e,W,he,_hl,hu⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  have hW : L=W := (canonical_unique hd he).1
  have ht : 2≤t := by omega
  have hm := (Direct196Overflow.ActualPrefixFromTwo.actual_prefix_mem_from_two
    t L d hd ht).2
  have hnone : lookupC Agent124.FwdW3.fset
      (wordCode (wordPrefix (columnSum d L) 3))=none :=
    of_decide_eq_true
      (List.all_eq_true.mp checked_bad_three (wordPrefix (columnSum d L) 3) hp)
  unfold Mem at hm
  rw [hnone] at hm
  exact Bool.false_ne_true hm

private def ranks : RankTree :=
  (.node 1113269282 [4,12,11,9,15,8,2] 2 (.node 1003539825 [2,6,5,9,17,13,10] 1 (.node 948709202 [1,3,2,14,18,6,5] 0 (.node 948675097 [1,3,2,9,18,16,5] 0 (.node 948675096 [1,3,2,9,18,16,4] 0 .empty .empty) .empty) (.node 948726084 [1,3,2,17,8,1,15] 0 .empty .empty)) (.node 1003573931 [2,6,5,14,17,3,11] 1 (.node 1003573930 [2,6,5,14,17,3,10] 1 (.node 1003539826 [2,6,5,9,17,13,11] 1 .empty .empty) .empty) (.node 1113269281 [4,12,11,9,15,8,1] 2 .empty .empty))) (.node 1766509387 [18,10,8,1,3,15,5] 4 (.node 1330190746 [9,5,4,0,11,17,5] 3 (.node 1330190743 [9,5,4,0,11,17,2] 3 (.node 1113269283 [4,12,11,9,15,8,3] 2 .empty .empty) .empty) (.node 1330190747 [9,5,4,0,11,17,6] 3 .empty .empty)) (.node 1766509395 [18,10,8,1,3,15,13] 4 (.node 1766509394 [18,10,8,1,3,15,12] 4 .empty .empty) (.node 1766509396 [18,10,8,1,3,15,14] 4 .empty .empty))))

private theorem checked_rank_widths :
    ranks.All (fun p _ => p.getD 0 0≠p.getD 6 0) := by
  decide +kernel

private theorem checked_fast :
    ranks.All (fun p r =>
      (fastPrefixPredecessors p).all
        (fun q => decide (q.take 3∈badThree) || checkBelow ranks r q)=true) := by
  decide +kernel

private theorem seed_actual_impossible
    (p : List Nat) (hseed : p.take 3∈badThree)
    (t L : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=p) : False := by
  have hthree := congrArg (fun xs : List Nat => xs.take 3) hp
  change wordPrefix (columnSum d L) 3=p.take 3 at hthree
  apply actual_bad_three_impossible t L d hL hd
  rw [hthree]
  exact hseed

private theorem ranked_actual_impossible :
    ∀ (r : Nat) (p : List Nat), lookup ranks p=some r →
      ∀ (t L : Nat) (d : Nat → Nat), 7≤L →
        Canonical (orbit 196 t) d L →
        wordPrefix (columnSum d L) 7=p → False := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro p hr t L d hL hd hp
    have hbad := lookup_all checked_rank_widths hr
    have hL8 := (fourCutPrior% actual_seven_nonreflection_width)
      t L d p hL hd hp hbad
    obtain ⟨e,K,he,hK,hmem⟩ :=
      (fourCutPrior% same_actual_seven_predecessor) t L d p hL8 hd hp
    have hrow := lookup_all checked_fast hr
    have hpart := List.all_eq_true.mp hrow (wordPrefix (columnSum e K) 7) hmem
    rcases Bool.or_eq_true_iff.mp hpart with hseed | hbelow
    · exact seed_actual_impossible (wordPrefix (columnSum e K) 7)
        (of_decide_eq_true hseed) (t-1) K e hK he rfl
    · obtain ⟨s,hs,hlt⟩ := checkBelow_sound hbelow
      exact ih s hlt (wordPrefix (columnSum e K) 7) hs (t-1) K e hK he rfl

theorem actual_eighteen_ten_eight_one_three_fifteen_impossible
    (t L W : Nat) (d : Nat → Nat) (hL : 7≤L)
    (hW : W=5 ∨ W=12 ∨ W=13 ∨ W=14)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 7=[18,10,8,1,3,15,W]) : False := by
  have hr : lookup ranks [18,10,8,1,3,15,W]=some 4 := by
    rcases hW with rfl | rfl | rfl | rfl <;> decide +kernel
  exact ranked_actual_impossible 4 [18,10,8,1,3,15,W] hr t L d hL hd hp

end Actual196EighteenTenEightOneThreeFifteenCuts

#print axioms Actual196EighteenTenEightOneThreeFifteenCuts.actual_eighteen_ten_eight_one_three_fifteen_impossible
