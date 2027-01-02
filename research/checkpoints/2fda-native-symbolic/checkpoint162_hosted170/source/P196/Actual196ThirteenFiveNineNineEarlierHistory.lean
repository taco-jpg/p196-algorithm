import Lean
import P196.Actual196TwoFourteenPZeroAOneTenFourteenZero
import P196.Actual196FifteenZeroSixteenSixNineObstruction
import P196.Actual196FourteenSourceNineReturnSlice01

/-!
The genuine predecessor [13,5,9,9] in the retained C9 z=0 history
has the SAME nongrowing predecessor [6,12,14,9].
The final source-nine alternative is retained. The competing final4
is excluded through its actual predecessor [3,6,7,2].
All scalar inversions and growth balances reuse accepted interfaces.
Both incoming modes of [6,12,14,9] remain open.
-/
namespace Actual196ThirteenFiveNineNineEarlierHistory

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "thirteenFiveNineHigh%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196TwoFourteenPZeroAOneTenFourteenZero
    (`Actual196TwoFourteenPZeroAOne ++ n.getId)))

macro "thirteenFiveNineLow%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196FifteenZeroSixteenSixNineObstruction
    (`Actual196FifteenZeroSixteenSixNineObstruction ++ n.getId)))

private theorem three_six_seven_small_growing_false
    (U : Nat) (hU : U≤2) (s : List Nat)
    (h : OverflowTail [6,7,U] s 12 1 1) : False := by
  obtain ⟨A,z,_s1,_hs0,hA,hz,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,w,_s2,_hs1,hB,hw,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,r,_s3,_hs2,_hC,hr,hy2,he2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨hAeq,hAc⟩ := growing_source_balance 3 3 1 A z w
    (by decide) (by decide) (by decide) hA hz hw hy0 he0 hy1
  rw [hAc,hAeq] at he1
  rw [hAeq] at hy1
  obtain ⟨hBeq,hBc⟩ := growing_source_balance 3 4 z B w r
    (by decide) (by decide) hz hB hw hr hy1 he1 hy2
  rw [hAc,hBc,hBeq] at he2
  rw [hBeq] at hy2
  have hb := growing_output_bounds 4 w U C r hw hr hy2 he2
  omega

private theorem three_six_nongrowing_head
    (U : Nat) (s : List Nat)
    (h : NoOverflow [3,6,7,U] s 0 0) :
    s.getD 0 0=1 ∧ s.getD 1 0=13 := by
  obtain ⟨A,z,_s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAeq,hz1,hAc⟩ := nongrowing_inverse_unique 3 A 0 0 z
    (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  change A=1 at hAeq
  change z=1 at hz1
  rw [hAc,hz1] at tail0
  obtain ⟨B,w,_s2,hs1,hB,hw,hy1,he1,_tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBeq,_hw0,_hBc⟩ := nongrowing_inverse_unique 6 B 0 1 w
    (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
  change B=13 at hBeq
  rw [hs0,hs1,hAeq,hBeq]
  exact ⟨rfl,rfl⟩

private theorem actual_three_six_seven_small_impossible
    (t L U : Nat) (d : Nat → Nat) (hL : 5≤L) (hU : U≤2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[3,6,7,U]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[3,6,7,U] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hprefix
    exact short_forward_nongrowing 3 [6,7,U] (by decide) (by decide)
      (three_six_seven_small_growing_false U hU) q K ha
      (by change 4≤K; exact hK) hprefix
  obtain ⟨e,K,he,hKL,_hw,_hm,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 3 6 7 U d hL hd hp hmode
  obtain ⟨h0,h1⟩ := three_six_nongrowing_head U _ hno
  change columnSum e K 0=1 at h0
  change columnSum e K 1=13 at h1
  have ht := actual_width_four_positive (t-1) K e (by omega) he
  exact Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
    (t-1) K e ht (by omega) he h0 (by omega)

private theorem six_twelve_fourteen_four_growing_false
    (s : List Nat) (h : OverflowTail [12,14,4] s 15 1 1) : False := by
  obtain ⟨A,z,_s1,_hs0,hA,hz,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,w,_s2,_hs1,hB,hw,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,r,_s3,_hs2,_hC,hr,hy2,he2,_tail2⟩ := overflow_uncons tail1
  obtain ⟨hAeq,hAc⟩ := growing_source_balance 6 6 1 A z w
    (by decide) (by decide) (by decide) hA hz hw hy0 he0 hy1
  rw [hAc,hAeq] at he1
  rw [hAeq] at hy1
  obtain ⟨hBeq,hBc⟩ := growing_source_balance 6 8 z B w r
    (by decide) (by decide) hz hB hw hr hy1 he1 hy2
  rw [hAc,hBc,hBeq] at he2
  rw [hBeq] at hy2
  have hb := growing_output_bounds 8 w 4 C r hw hr hy2 he2
  omega

private theorem six_twelve_fourteen_four_nongrowing_source
    (s : List Nat) (h : NoOverflow [6,12,14,4] s 0 0) :
    s=[3,6,7,2] := by
  obtain ⟨A,z,_s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAeq,hz0,hAc⟩ := nongrowing_inverse_unique 6 A 0 0 z
    (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  change A=3 at hAeq
  change z=0 at hz0
  rw [hAc,hz0] at tail0
  obtain ⟨B,w,_s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBeq,hw0,hBc⟩ := nongrowing_inverse_unique 12 B 0 0 w
    (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
  change B=6 at hBeq
  change w=0 at hw0
  rw [hBc,hw0] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hCeq,hr0,hCc⟩ := nongrowing_inverse_unique 14 C 0 0 r
    (by decide) (by decide) (by decide) hC (by decide) hr hy2 he2
  change C=7 at hCeq
  change r=0 at hr0
  rw [hCc,hr0] at tail2
  obtain ⟨D,v,_s4,hs3,hD,hv,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨hDeq,_hv0,_hDc⟩ := nongrowing_inverse_unique 4 D 0 0 v
    (by decide) (by decide) (by decide) hD (by decide) hv hy3 he3
  change D=2 at hDeq
  cases tail3
  rw [hs0,hs1,hs2,hs3,hAeq,hBeq,hCeq,hDeq]

private theorem actual_six_twelve_fourteen_four_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[6,12,14,4]) : False := by
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[6,12,14,4] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK hprefix
    exact short_forward_nongrowing 6 [12,14,4] (by decide) (by decide)
      six_twelve_fourteen_four_growing_false q K ha
      (by change 4≤K; exact hK) hprefix
  obtain ⟨e,K,he,hKL,_hw,_hm,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 6 12 14 4 d hL hd hp hmode
  have hs := six_twelve_fourteen_four_nongrowing_source _ hno
  exact actual_three_six_seven_small_impossible
    (t-1) K 2 e (by omega) (by decide) he hs

private theorem thirteen_five_nine_nine_nongrowing_source
    (s : List Nat) (h : NoOverflow [13,5,9,9] s 0 0) :
    s=[6,12,14,4] ∨ s=[6,12,14,9] := by
  obtain ⟨A,z,_s1,hs0,hA,hz,hy0,he0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hAeq,hz1,hAc⟩ := nongrowing_inverse_unique 13 A 0 0 z
    (by decide) (by decide) (by decide) hA (by decide) hz hy0 he0
  change A=6 at hAeq
  change z=1 at hz1
  rw [hAc,hz1] at tail0
  obtain ⟨B,w,_s2,hs1,hB,hw,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨hBeq,hw1,hBc⟩ := nongrowing_inverse_unique 5 B 0 1 w
    (by decide) (by decide) (by decide) hB (by decide) hw hy1 he1
  change B=12 at hBeq
  change w=1 at hw1
  rw [hBc,hw1] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hC14,hr0,hCc⟩ :=
    (thirteenFiveNineHigh% nine_lower_one_one_boundary) C r hC hr hy2 he2
  rw [hCc,hr0] at tail2
  obtain ⟨D,v,_s4,hs3,_hD,hv,hy3,he3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨_hv0,hDcases⟩ :=
    (thirteenFiveNineLow% nongrowing_nine_lower_one) D v hv hy3 he3
  cases tail3
  rcases hDcases with ⟨hD4,_hDc⟩ | ⟨hD9,_hDc⟩
  · left
    rw [hs0,hs1,hs2,hs3,hAeq,hBeq,hC14,hD4]
  · right
    rw [hs0,hs1,hs2,hs3,hAeq,hBeq,hC14,hD9]

def ThirteenFiveNineNineEarlierHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  0<t ∧ 5≤L ∧ ∃ (e : Nat → Nat) (K : Nat),
    5≤K ∧ t-1<t ∧
    SameNongrowingFourStep t L d e K [13,5,9,9] [6,12,14,9]

theorem actual_thirteen_five_nine_nine_earlier_history
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[13,5,9,9]) :
    ThirteenFiveNineNineEarlierHistory t L d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hmode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[13,5,9,9] →
      DecimalDigits.carry q K=0 := by
    intro q K ha _hK hprefix
    have h0 := congrArg (fun s : List Nat => s.getD 0 0) hprefix
    change nextColumns q K 0=13 at h0
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,hw,hm,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 13 5 9 9 d hL hd hp hmode
  have hs : wordPrefix (columnSum e K) 4=[6,12,14,9] := by
    rcases thirteen_five_nine_nine_nongrowing_source _ hno with hbad | hgood
    · exact False.elim
        (actual_six_twelve_fourteen_four_impossible (t-1) K e (by omega) he hbad)
    · exact hgood
  exact ⟨ht,hL,e,K,by omega,by omega,he,hKL,hw,hm,ho,hp,hs,hno⟩

end Actual196ThirteenFiveNineNineEarlierHistory

#print axioms Actual196ThirteenFiveNineNineEarlierHistory.actual_thirteen_five_nine_nine_earlier_history
