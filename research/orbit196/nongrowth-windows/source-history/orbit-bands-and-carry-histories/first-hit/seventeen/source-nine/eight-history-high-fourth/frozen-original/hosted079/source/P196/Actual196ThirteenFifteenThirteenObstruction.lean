import P196.Actual196FourteenSourceEighteenZeroReturnStructure
import P196.Actual196BSecondNongrowingRootOneGrowingRestriction

/-!
A short actual predecessor obstruction needed by the surviving E8 low-fifth
growing source. The same canonical row is followed at each earlier time.
Every positive-time fact is derived from its unchanged width, without a
new age premise. This does not rely on the time100 A124 forward invariant.
All existing frame, mode and head-one APIs are reused with zero helper credit.
-/
namespace Actual196ThirteenFifteenThirteenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection Direct196Overflow Agent124.FastPred
open SevenColumn (NoOverflow OverflowTail)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem three_eight_large_growing_false
    (v : Nat) (hv : 16 ≤ v) (s : List Nat)
    (h : OverflowTail [8,v] s 12 1 1) : False := by
  obtain ⟨a,p,_s1,_hs0,ha,hp,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨b,u,_s2,_hs1,_hb,hu,hy1,he1,_tail1⟩ := overflow_uncons tail0
  obtain ⟨hfirst,hlower⟩ := growing_source_balance 3 5 1 a p u
    (by decide) (by decide) (by decide) ha hp hu hy0 he0 hy1
  rw [hlower,hfirst] at he1
  rw [hfirst] at hy1
  have hbound := growing_output_bounds 5 p v b u hp hu hy1 he1
  omega

private theorem three_eight_nongrowing_source
    (s : List Nat) (h : NoOverflow [3,8] s 0 0) :
    s = [1,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=1 ∧ z0=1 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=14 ∧ z1=0 ∧ SevenColumn.carry a1 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  cases tail1
  rw [hs0,hs1,hf0.1,hf1.1]

theorem actual_three_eight_large_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 4 ≤ L) (hv : 16 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [3,8,v]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : L ≤ K+1 := by rw [← hw]; unfold nextWidth; split <;> omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hn := short_forward_nongrowing 3 [8,v] (by decide) (by decide)
    (three_eight_large_growing_false v hv) q K ha (by change 3 ≤ K; omega) hip
  have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
  have hzero := congrArg (fun s : List Nat => s.getD 0 0) hip
  have hsecond := congrArg (fun s : List Nat => s.getD 1 0) hip
  change nextColumns q K 0=3 at hzero
  change nextColumns q K 1=8 at hsecond
  have hip2 : wordPrefix (nextColumns q K) 2 = [3,8] := by
    change [nextColumns q K 0,nextColumns q K 1] = [3,8]
    rw [hzero,hsecond]
  have hno := nongrowing_prefix q K 2 [3,8] ha (by omega) hn hip2
  have hs := three_eight_nongrowing_source _ hno
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hs
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hs
  change q 0=1 at h0
  change q 1=14 at h1
  have hprev := actual_width_four_positive (t-1) K e (by omega) he
  exact Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
    (t-1) K e hprev (by omega) he h0 (by change 11 ≤ q 1; omega)

private theorem six_seventeen_growing_false
    (v : Nat) (s : List Nat) (h : OverflowTail [17,v] s 15 1 1) :
    False := by
  obtain ⟨a,z,_tail,_hs,_ha,hz,hy,he,_hrest⟩ := overflow_uncons h
  have hb := growing_output_bounds 6 1 17 a z (by decide) hz hy he
  omega

private theorem six_seventeen_sixteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [6,17,16] s 0 0) :
    s = [3,8,18] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=3 ∧ z0=0 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=8 ∧ z1=1 ∧ SevenColumn.carry a1 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : a2=18 ∧ z2=0 ∧ SevenColumn.carry a2 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  cases tail2
  rw [hs0,hs1,hs2,hf0.1,hf1.1,hf2.1]

theorem actual_six_seventeen_sixteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [6,17,16]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : L ≤ K+1 := by rw [← hw]; unfold nextWidth; split <;> omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hn := short_forward_nongrowing 6 [17,16] (by decide) (by decide)
    (six_seventeen_growing_false 16) q K ha (by change 3 ≤ K; omega) hip
  have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
  have hno := nongrowing_prefix q K 3 [6,17,16] ha (by omega) hn hip
  have hs := six_seventeen_sixteen_nongrowing_source _ hno
  exact actual_three_eight_large_impossible (t-1) K 18 e
    (by omega) (by decide) he hs

private theorem thirteen_fifteen_thirteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [13,15,13] s 0 0) :
    s = [6,17,16] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,he0,tail0⟩ := nongrowing_uncons h
  have hf0 : a0=6 ∧ z0=1 ∧ SevenColumn.carry a0 0=0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy0 he0 ⊢
    omega
  rw [hf0.2.2,hf0.2.1] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,he1,tail1⟩ := nongrowing_uncons tail0
  have hf1 : a1=17 ∧ z1=1 ∧ SevenColumn.carry a1 0=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 he1 ⊢
    omega
  rw [hf1.2.2,hf1.2.1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,he2,tail2⟩ := nongrowing_uncons tail1
  have hf2 : a2=16 ∧ z2=0 ∧ SevenColumn.carry a2 1=1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 he2 ⊢
    omega
  cases tail2
  rw [hs0,hs1,hs2,hf0.1,hf1.1,hf2.1]

theorem actual_thirteen_fifteen_thirteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [13,15,13]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hw,hcols⟩ := ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  have hmax : L ≤ K+1 := by rw [← hw]; unfold nextWidth; split <;> omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hzero := congrArg (fun s : List Nat => s.getD 0 0) hip
  change nextColumns q K 0=13 at hzero
  have hn := forward_head_gt_ten_nongrowing q K ha (by omega)
  have hKL : K=L := by simpa only [nextWidth,hn,if_true] using hw
  have hno := nongrowing_prefix q K 3 [13,15,13] ha (by omega) hn hip
  have hs := thirteen_fifteen_thirteen_nongrowing_source _ hno
  exact actual_six_seventeen_sixteen_impossible (t-1) K e (by omega) he hs

#print axioms actual_three_eight_large_impossible
#print axioms actual_six_seventeen_sixteen_impossible
#print axioms actual_thirteen_fifteen_thirteen_impossible

end Actual196ThirteenFifteenThirteenObstruction
