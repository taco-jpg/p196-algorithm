import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Actual196TwoFourteenPZeroAOneNineNineEleven

/-! SOURCE_ONLY_UNCOMPILED.
The direct-low head [4,9,15,5,16] is excluded at own width at least6.
The same NG predecessors [2,4,17,12,7] and [1,2,8,16,3] are retained.
Root supplied the initial branch and scalar direction; this source applies
accepted modes and inverse APIs directly, without copying their proofs.
-/
namespace Direct196Overflow.BFourNineFifteenFiveSixteenImpossible
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow lowDigit OverflowTail)
open Actual196FourteenSourceNineReturnSlice
  (overflow_uncons growing_prefix_frame image_four actual_width_four_positive)
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance)
open Actual196BSecondNongrowingRootOneLowFourStepMode
  (actual_head_one_growing_predecessor)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

macro "accepted49155Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

macro "accepted49155Nine[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenPZeroAOneNineNineEleven
  let space := `Actual196TwoFourteenPZeroAOne
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem sixteen_three_cell_impossible
    (p z r a : Nat) (pbit : p<2) (zbit : z<2) (rbit : r<2)
    (bound : a<19)
    (reverse : SevenColumn.carry a r=z)
    (sixteen : 16=lowDigit a p+lowDigit (7+9*p) z)
    (small : lowDigit a r≤3) : False := by
  have rem0 := Nat.mod_add_div a 10
  have rem1 := Nat.mod_add_div (a+1) 10
  have mod0 := Nat.mod_lt a (by decide : 0<10)
  have mod1 := Nat.mod_lt (a+1) (by decide : 0<10)
  rcases (show p=0 ∨ p=1 by omega) with rfl | rfl <;>
    rcases (show z=0 ∨ z=1 by omega) with rfl | rfl <;>
    rcases (show r=0 ∨ r=1 by omega) with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit,
      Nat.add_zero,Nat.zero_add,Nat.mul_zero,Nat.mul_one] at * <;> omega

private theorem one_two_eight_sixteen_three_growing_impossible
    (s : List Nat) (raw : OverflowTail [2,8,16,3] s 10 1 1) : False := by
  obtain ⟨a,z,s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons raw
  obtain ⟨b,w,s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨c,r,s3,_hs3,hc,hr,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨_d,u,_s4,_hs4,_hd,hu,hy4,hv4,_tail4⟩ := overflow_uncons tail3
  obtain ⟨source1,low1⟩ := growing_source_balance 1 1 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy1 hv1 hy2
  rw [low1,source1] at hv2
  rw [source1] at hy2
  obtain ⟨source2,low2⟩ := growing_source_balance 1 7 z b w r
    (by decide) (by decide) hz hb hw hr hy2 hv2 hy3
  rw [low1,low2,source2] at hv3
  rw [low1,low2] at hv4
  have small : lowDigit c u≤3 := by omega
  exact sixteen_three_cell_impossible w r u c hw hr hu hc hy4 hv3 small

theorem actual_one_two_eight_sixteen_three_impossible
    (t L : Nat) (d : Nat → Nat) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[1,2,8,16,3]) : False := by
  have positive := actual_width_four_positive t L d (by omega) can
  have first : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have head4 : wordPrefix (columnSum d L) 4=[1,2,8,16] :=
    congrArg (List.take 4) head
  have fifth : columnSum d L 4=3 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) head
  obtain ⟨x,K,canX,next,maps,one⟩ :=
    actual_head_one_growing_predecessor t L d positive (by omega) can first
  let q := columnSum x K
  have ad : Admissible K q := canonical_admissible _ _ _ canX
  change carry q K=1 at one
  change nextWidth q K=L at next
  have width : K+1=L := by simpa [nextWidth,one] using next
  have image4 : wordPrefix (nextColumns q K) 4=[1,2,8,16] :=
    (image_four q K L d (by omega) maps).trans head4
  have image5 : wordPrefix (nextColumns q K) 5=[1,2,8,16,3] := by
    change wordPrefix (nextColumns q K) 4 ++ [nextColumns q K 4]=[1,2,8,16,3]
    rw [image4,maps 4 (by omega),fifth]
  have frame := growing_prefix_frame 1 [2,8,16,3] q K ad
    (by change 5≤K; omega) one image5
  have raw : OverflowTail [2,8,16,3] (segment q 1 4) 10 1 1 := by
    simpa only [SevenColumn.overflowFirst] using frame.2
  exact one_two_eight_sixteen_three_growing_impossible _ raw


private theorem two_four_seventeen_twelve_seven_nongrowing_source
    (q : Nat → Nat) (L : Nat) (ad : Admissible L q) (room : 5≤L)
    (zero : carry q L=0)
    (head : wordPrefix (nextColumns q L) 5=[2,4,17,12,7]) :
    wordPrefix q 5=[1,2,8,16,3] := by
  have y0 : nextColumns q L 0=2 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have cell0 := accepted49155Ten[ng_cell] q L 0 0 0 2 ad
    (by omega) zero rfl (by simpa using zero) y0
  obtain ⟨h0,f1,l1⟩ := accepted49155Ten[ng_old_inverse]
    (q 0) 0 0 2 (carry q 1) (carry q (L-1)) cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=1 at h0
  change carry q (L-1)=0 at f1
  change carry q 1=0 at l1
  have y1 : nextColumns q L 1=4 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have cell1 := accepted49155Ten[ng_cell] q L 1 0 0 4 ad
    (by omega) zero l1 f1 y1
  obtain ⟨h1,f2,l2⟩ := accepted49155Ten[ng_old_inverse]
    (q 1) 0 0 4 (carry q 2) (carry q (L-2)) cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=2 at h1
  change carry q (L-2)=0 at f2
  change carry q 2=0 at l2
  have y2 : nextColumns q L 2=17 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell2 := accepted49155Ten[ng_cell] q L 2 0 0 17 ad
    (by omega) zero l2 f2 y2
  obtain ⟨h2,f3,l3⟩ := accepted49155Ten[ng_old_inverse]
    (q 2) 0 0 17 (carry q 3) (carry q (L-3)) cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=8 at h2
  change carry q (L-3)=1 at f3
  change carry q 3=0 at l3
  have y3 : nextColumns q L 3=12 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell3 := accepted49155Ten[ng_cell] q L 3 0 1 12 ad
    (by omega) zero l3 f3 y3
  obtain ⟨h3,f4,l4⟩ := accepted49155Ten[ng_old_inverse]
    (q 3) 0 1 12 (carry q 4) (carry q (L-4)) cell3
    (by decide) (by decide) (by decide) (by decide)
  change q 3=16 at h3
  change carry q (L-4)=0 at f4
  change carry q 4=1 at l4
  have y4 : nextColumns q L 4=7 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) head
  have cell4 := accepted49155Ten[ng_cell] q L 4 1 0 7 ad
    (by omega) zero l4 f4 y4
  obtain ⟨h4,_f5,_l5⟩ := accepted49155Ten[ng_old_inverse]
    (q 4) 1 0 7 (carry q 5) (carry q (L-5)) cell4
    (by decide) (by decide) (by decide) (by decide)
  change q 4=3 at h4
  change [q 0,q 1,q 2,q 3,q 4]=[1,2,8,16,3]
  rw [h0,h1,h2,h3,h4]

theorem actual_two_four_seventeen_twelve_seven_impossible
    (t L : Nat) (d : Nat → Nat) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[2,4,17,12,7]) : False := by
  have head4 : wordPrefix (columnSum d L) 4=[2,4,17,12] :=
    congrArg (List.take 4) head
  have fifth : columnSum d L 4=7 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) head
  have mode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[2,4,17,12] → carry q K=0 := by
    intro q K ad hK hp
    exact Actual196FourteenSourceEighteenZeroReturn.short_forward_nongrowing
      2 [4,17,12] (by decide) (by decide)
      (accepted49155Nine[two_four_seventeen_growing_impossible] 12)
      q K ad (by change 4≤K; omega) hp
  obtain ⟨x,K,canX,width,_next,maps,zero,_raw⟩ :=
    Actual196FourteenSourceEighteenZeroReturn.actual_nongrowing_four_relation
      t L 2 4 17 12 d (by omega) can head4 mode
  let q := columnSum x K
  have ad : Admissible K q := canonical_admissible _ _ _ canX
  change carry q K=0 at zero
  have image4 : wordPrefix (nextColumns q K) 4=[2,4,17,12] :=
    (image_four q K L d (by omega) maps).trans head4
  have image5 : wordPrefix (nextColumns q K) 5=[2,4,17,12,7] := by
    change wordPrefix (nextColumns q K) 4 ++ [nextColumns q K 4]=[2,4,17,12,7]
    rw [image4,maps 4 (by omega),fifth]
  have source5 := two_four_seventeen_twelve_seven_nongrowing_source
    q K ad (by omega) zero image5
  exact actual_one_two_eight_sixteen_three_impossible
    (t-1) K x (by omega) canX source5

private theorem four_nine_fifteen_five_sixteen_growing_impossible
    (s : List Nat) (raw : OverflowTail [9,15,5,16] s 13 1 1) : False := by
  obtain ⟨a,z,s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons raw
  obtain ⟨b,w,s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨c,r,s3,_hs3,hc,hr,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨d,u,_s4,_hs4,_hd,hu,hy4,hv4,_tail4⟩ := overflow_uncons tail3
  obtain ⟨source1,low1⟩ := growing_source_balance 4 5 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy1 hv1 hy2
  rw [low1,source1] at hv2
  rw [source1] at hy2
  obtain ⟨_z0,w1,source2,low2⟩ :=
    accepted49155Nine[five_fifteen_source_boundary] z b w hz hb hw hy2 hv2
  rw [source2,w1] at hy3
  have rone : r=1 := by
    change (9+r)/10=1 at hy3
    omega
  rw [low1,low2,source2,rone] at hv3
  change 5=c%10 at hv3
  rw [rone] at hy4
  have source3 : c=15 := by
    have division := Nat.mod_add_div c 10
    change (c+u)/10=1 at hy4
    omega
  rw [low1,low2,source3] at hv4
  change 16=(d+1)%10+(15+u)%10 at hv4
  have rightBound : (15+u)%10≤6 := by
    rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> decide
  have leftBound := Nat.mod_lt (d+1) (by decide : 0<10)
  omega


private theorem four_nine_fifteen_five_sixteen_nongrowing_source
    (q : Nat → Nat) (L : Nat) (ad : Admissible L q) (room : 5≤L)
    (zero : carry q L=0)
    (head : wordPrefix (nextColumns q L) 5=[4,9,15,5,16]) :
    wordPrefix q 5=[2,4,17,12,7] := by
  have y0 : nextColumns q L 0=4 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have cell0 := accepted49155Ten[ng_cell] q L 0 0 0 4 ad
    (by omega) zero rfl (by simpa using zero) y0
  obtain ⟨h0,f1,l1⟩ := accepted49155Ten[ng_old_inverse]
    (q 0) 0 0 4 (carry q 1) (carry q (L-1)) cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=2 at h0
  change carry q (L-1)=0 at f1
  change carry q 1=0 at l1
  have y1 : nextColumns q L 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have cell1 := accepted49155Ten[ng_cell] q L 1 0 0 9 ad
    (by omega) zero l1 f1 y1
  obtain ⟨h1,l2,f2⟩ := accepted49155Ten[ng_zero_zero_nine_bit]
    (q 1) (carry q 2) (carry q (L-2)) 1 (by decide) cell1
  change q 1=4 at h1
  change carry q (L-2)=1 at f2
  change carry q 2=0 at l2
  have y2 : nextColumns q L 2=15 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell2 := accepted49155Ten[ng_cell] q L 2 0 1 15 ad
    (by omega) zero l2 f2 y2
  obtain ⟨h2,f3,l3⟩ := accepted49155Ten[ng_old_inverse]
    (q 2) 0 1 15 (carry q 3) (carry q (L-3)) cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=17 at h2
  change carry q (L-3)=1 at f3
  change carry q 3=1 at l3
  have y3 : nextColumns q L 3=5 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell3 := accepted49155Ten[ng_cell] q L 3 1 1 5 ad
    (by omega) zero l3 f3 y3
  obtain ⟨h3,f4,l4⟩ := accepted49155Ten[ng_old_inverse]
    (q 3) 1 1 5 (carry q 4) (carry q (L-4)) cell3
    (by decide) (by decide) (by decide) (by decide)
  change q 3=12 at h3
  change carry q (L-4)=0 at f4
  change carry q 4=1 at l4
  have y4 : nextColumns q L 4=16 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) head
  have cell4 := accepted49155Ten[ng_cell] q L 4 1 0 16 ad
    (by omega) zero l4 f4 y4
  obtain ⟨h4,_f5,_l5⟩ := accepted49155Ten[ng_old_inverse]
    (q 4) 1 0 16 (carry q 5) (carry q (L-5)) cell4
    (by decide) (by decide) (by decide) (by decide)
  change q 4=7 at h4
  change [q 0,q 1,q 2,q 3,q 4]=[2,4,17,12,7]
  rw [h0,h1,h2,h3,h4]

theorem actual_four_nine_fifteen_five_sixteen_impossible
    (t L : Nat) (d : Nat → Nat) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[4,9,15,5,16]) : False := by
  have positive := actual_width_four_positive t L d (by omega) can
  have head4 : wordPrefix (columnSum d L) 4=[4,9,15,5] :=
    congrArg (List.take 4) head
  have fifth : columnSum d L 4=16 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) head
  obtain ⟨x,K,canX,next,maps⟩ :=
    ZeroGapASecondActual.previous_columns t L d positive can
  let q := columnSum x K
  have ad : Admissible K q := canonical_admissible _ _ _ canX
  change nextWidth q K=L at next
  have maximum : nextWidth q K≤K+1 := by
    unfold nextWidth
    split <;> omega
  have sourceRoom : 5≤K := by omega
  have image4 : wordPrefix (nextColumns q K) 4=[4,9,15,5] :=
    (image_four q K L d (by omega) maps).trans head4
  have image5 : wordPrefix (nextColumns q K) 5=[4,9,15,5,16] := by
    change wordPrefix (nextColumns q K) 4 ++ [nextColumns q K 4]=[4,9,15,5,16]
    rw [image4,maps 4 (by omega),fifth]
  by_cases zero : carry q K=0
  · have width : K=L := by simpa [nextWidth,zero] using next
    have source5 := four_nine_fifteen_five_sixteen_nongrowing_source
      q K ad sourceRoom zero image5
    exact actual_two_four_seventeen_twelve_seven_impossible
      (t-1) K x (by omega) canX source5
  · have bound := carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
    have one : carry q K=1 := by omega
    have frame := growing_prefix_frame 4 [9,15,5,16] q K ad sourceRoom one image5
    have raw : OverflowTail [9,15,5,16] (segment q 1 4) 13 1 1 := by
      simpa only [SevenColumn.overflowFirst] using frame.2
    exact four_nine_fifteen_five_sixteen_growing_impossible _ raw

end Direct196Overflow.BFourNineFifteenFiveSixteenImpossible
#print axioms Direct196Overflow.BFourNineFifteenFiveSixteenImpossible.actual_one_two_eight_sixteen_three_impossible
#print axioms Direct196Overflow.BFourNineFifteenFiveSixteenImpossible.actual_two_four_seventeen_twelve_seven_impossible
#print axioms Direct196Overflow.BFourNineFifteenFiveSixteenImpossible.actual_four_nine_fifteen_five_sixteen_impossible
