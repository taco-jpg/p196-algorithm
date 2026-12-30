import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Actual196TwoFourteenPZeroAOneNineNineEleven

/-! SOURCE_ONLY_UNCOMPILED.
The two nongrowing low-fifth branches behind [4,9,15,1].
The accepted two-four-seventeen growing obstruction and actual head-one mode
are reused directly, with every actual predecessor and width accounted for.
-/
namespace Direct196Overflow.BTwoFourSeventeenTenFifthObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow lowDigit OverflowTail)
open Actual196FourteenSourceNineReturnSlice
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
macro "accepted241710Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩
macro "accepted241710Nine[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenPZeroAOneNineNineEleven
  let space := `Actual196TwoFourteenPZeroAOne
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem one_two_eight_fifteen_zero_growing_impossible
    (s : List Nat) (raw : OverflowTail [2,8,15,0] s 10 1 1) : False := by
  obtain ⟨a,z,s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons raw
  obtain ⟨c,w,s2,_hs2,hc,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨d,r,s3,_hs3,hd,hr,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨f,u,s4,_hs4,_hf,hu,hy4,hv4,_tail4⟩ := overflow_uncons tail3
  obtain ⟨source1,low1⟩ := growing_source_balance 1 1 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy1 hv1 hy2
  rw [low1,source1] at hv2
  rw [source1] at hy2
  obtain ⟨source2,low2⟩ := growing_source_balance 1 7 z c w r
    (by decide) (by decide) hz hc hw hr hy2 hv2 hy3
  rw [low1,low2,source2] at hv3
  rw [source2] at hy3
  obtain ⟨source3,low3⟩ := growing_source_balance 7 8 w d r u
    (by decide) (by decide) hw hd hr hu hy3 hv3 hy4
  rw [low1,low2,low3,source3] at hv4
  rw [source3] at hy4
  have bound := growing_output_bounds 8 r 0 f u hr hu hy4 hv4
  omega

theorem actual_one_two_eight_fifteen_zero_impossible
    (t L : Nat) (d : Nat → Nat) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[1,2,8,15,0]) : False := by
  have clock := actual_width_five_three t L d (by omega) can
  have first : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have head4 : wordPrefix (columnSum d L) 4=[1,2,8,15] :=
    congrArg (List.take 4) head
  have fifth : columnSum d L 4=0 :=
    congrArg (fun xs : List Nat => xs.getD 4 0) head
  obtain ⟨x,K,canX,next,maps,one⟩ :=
    actual_head_one_growing_predecessor t L d (by omega) (by omega) can first
  let q := columnSum x K
  have ad : Admissible K q := canonical_admissible _ _ _ canX
  change carry q K=1 at one
  change nextWidth q K=L at next
  have width : K+1=L := by simpa [nextWidth,one] using next
  have image4 : wordPrefix (nextColumns q K) 4=[1,2,8,15] :=
    (image_four q K L d (by omega) maps).trans head4
  have image5 : wordPrefix (nextColumns q K) 5=[1,2,8,15,0] := by
    change wordPrefix (nextColumns q K) 4 ++ [nextColumns q K 4]=[1,2,8,15,0]
    rw [image4,maps 4 (by omega),fifth]
  have frame := growing_prefix_frame 1 [2,8,15,0] q K ad
    (by change 5≤K; omega) one image5
  have raw : OverflowTail [2,8,15,0] (segment q 1 4) 10 1 1 := by
    simpa only [SevenColumn.overflowFirst] using frame.2
  exact one_two_eight_fifteen_zero_growing_impossible _ raw

private theorem two_four_seventeen_ten_nongrowing_ports
    (q : Nat → Nat) (L : Nat) (ad : Admissible L q) (room : 4≤L)
    (zero : carry q L=0)
    (head : wordPrefix (nextColumns q L) 4=[2,4,17,10]) :
    wordPrefix q 4=[1,2,8,15] ∧ carry q 4=1 ∧ carry q (L-4)=0 := by
  have y0 : nextColumns q L 0=2 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have cell0 := accepted241710Ten[ng_cell] q L 0 0 0 2 ad
    (by omega) zero rfl (by simpa using zero) y0
  obtain ⟨h0,f1,l1⟩ := accepted241710Ten[ng_old_inverse]
    (q 0) 0 0 2 (carry q 1) (carry q (L-1)) cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=1 at h0
  change carry q (L-1)=0 at f1
  change carry q 1=0 at l1
  have y1 : nextColumns q L 1=4 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have cell1 := accepted241710Ten[ng_cell] q L 1 0 0 4 ad
    (by omega) zero l1 f1 y1
  obtain ⟨h1,f2,l2⟩ := accepted241710Ten[ng_old_inverse]
    (q 1) 0 0 4 (carry q 2) (carry q (L-2)) cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=2 at h1
  change carry q (L-2)=0 at f2
  change carry q 2=0 at l2
  have y2 : nextColumns q L 2=17 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell2 := accepted241710Ten[ng_cell] q L 2 0 0 17 ad
    (by omega) zero l2 f2 y2
  obtain ⟨h2,f3,l3⟩ := accepted241710Ten[ng_old_inverse]
    (q 2) 0 0 17 (carry q 3) (carry q (L-3)) cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=8 at h2
  change carry q (L-3)=1 at f3
  change carry q 3=0 at l3
  have y3 : nextColumns q L 3=10 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell3 := accepted241710Ten[ng_cell] q L 3 0 1 10 ad
    (by omega) zero l3 f3 y3
  obtain ⟨h3,f4,l4⟩ := accepted241710Ten[ng_old_inverse]
    (q 3) 0 1 10 (carry q 4) (carry q (L-4)) cell3
    (by decide) (by decide) (by decide) (by decide)
  change q 3=15 at h3
  change carry q (L-4)=0 at f4
  change carry q 4=1 at l4
  refine ⟨?_,l4,f4⟩
  rw [prefix_four,h0,h1,h2,h3]

theorem actual_two_four_seventeen_ten_low_fifth_impossible
    (t L h : Nat) (d : Nat → Nat) (room : 6≤L) (hbit : h<2)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[2,4,17,10,2*h]) : False := by
  have head4 : wordPrefix (columnSum d L) 4=[2,4,17,10] :=
    congrArg (List.take 4) head
  have fifth : columnSum d L 4=2*h :=
    congrArg (fun xs : List Nat => xs.getD 4 0) head
  have mode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[2,4,17,10] → carry q K=0 := by
    intro q K ad hK hp
    exact short_forward_nongrowing 2 [4,17,10] (by decide) (by decide)
      (accepted241710Nine[two_four_seventeen_growing_impossible] 10)
      q K ad (by change 4≤K; omega) hp
  obtain ⟨x,K,canX,width,_next,maps,zero,_raw⟩ :=
    actual_nongrowing_four_relation t L 2 4 17 10 d (by omega) can head4 mode
  subst K
  let q := columnSum x L
  have ad : Admissible L q := canonical_admissible _ _ _ canX
  change carry q L=0 at zero
  have image4 : wordPrefix (nextColumns q L) 4=[2,4,17,10] :=
    (image_four q L L d (by omega) maps).trans head4
  obtain ⟨source4,low4,far4⟩ :=
    two_four_seventeen_ten_nongrowing_ports q L ad (by omega) zero image4
  have image5 : nextColumns q L 4=2*h := (maps 4 (by omega)).trans fifth
  have cell4 := accepted241710Ten[ng_cell] q L 4 1 0 (2*h)
    ad (by omega) zero low4 far4 image5
  rcases (show h=0 ∨ h=1 by omega) with rfl | rfl
  · obtain ⟨_bound,_alow,_bfar,lower,upper,balance⟩ := cell4
    omega
  · obtain ⟨source5,_far5,_low5⟩ := accepted241710Ten[ng_old_inverse]
      (q 4) 1 0 2 (carry q 5) (carry q (L-5)) cell4
      (by decide) (by decide) (by decide) (by decide)
    change q 4=0 at source5
    have source : wordPrefix q 5=[1,2,8,15,0] := by
      change wordPrefix q 4 ++ [q 4]=[1,2,8,15,0]
      rw [source4,source5]
    exact actual_one_two_eight_fifteen_zero_impossible (t-1) L x room canX source

private theorem four_nine_fifteen_one_nongrowing_ports
    (q : Nat → Nat) (L : Nat) (ad : Admissible L q) (room : 4≤L)
    (zero : carry q L=0)
    (head : wordPrefix (nextColumns q L) 4=[4,9,15,1]) :
    wordPrefix q 4=[2,4,17,10] ∧ carry q 4=1 ∧ carry q (L-4)=0 := by
  have y0 : nextColumns q L 0=4 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) head
  have cell0 := accepted241710Ten[ng_cell] q L 0 0 0 4 ad
    (by omega) zero rfl (by simpa using zero) y0
  obtain ⟨h0,f1,l1⟩ := accepted241710Ten[ng_old_inverse]
    (q 0) 0 0 4 (carry q 1) (carry q (L-1)) cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=2 at h0
  change carry q (L-1)=0 at f1
  change carry q 1=0 at l1
  have y1 : nextColumns q L 1=9 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) head
  have cell1 := accepted241710Ten[ng_cell] q L 1 0 0 9 ad
    (by omega) zero l1 f1 y1
  obtain ⟨h1,l2,f2⟩ := accepted241710Ten[ng_zero_zero_nine_bit]
    (q 1) (carry q 2) (carry q (L-2)) 1 (by decide) cell1
  change q 1=4 at h1
  change carry q (L-2)=1 at f2
  change carry q 2=0 at l2
  have y2 : nextColumns q L 2=15 :=
    congrArg (fun xs : List Nat => xs.getD 2 0) head
  have cell2 := accepted241710Ten[ng_cell] q L 2 0 1 15 ad
    (by omega) zero l2 f2 y2
  obtain ⟨h2,f3,l3⟩ := accepted241710Ten[ng_old_inverse]
    (q 2) 0 1 15 (carry q 3) (carry q (L-3)) cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=17 at h2
  change carry q (L-3)=1 at f3
  change carry q 3=1 at l3
  have y3 : nextColumns q L 3=1 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) head
  have cell3 := accepted241710Ten[ng_cell] q L 3 1 1 1 ad
    (by omega) zero l3 f3 y3
  obtain ⟨h3,f4,l4⟩ := accepted241710Ten[ng_old_inverse]
    (q 3) 1 1 1 (carry q 4) (carry q (L-4)) cell3
    (by decide) (by decide) (by decide) (by decide)
  change q 3=10 at h3
  change carry q (L-4)=0 at f4
  change carry q 4=1 at l4
  refine ⟨?_,l4,f4⟩
  rw [prefix_four,h0,h1,h2,h3]

theorem actual_nongrowing_to_four_nine_fifteen_one_low_fifth_impossible
    (t L h : Nat) (d : Nat → Nat) (room : 6≤L) (hbit : h<2)
    (can : Canonical (orbit 196 t) d L)
    (zero : carry (columnSum d L) L=0)
    (head : wordPrefix (nextColumns (columnSum d L) L) 5=[4,9,15,1,1+5*h]) :
    False := by
  let q := columnSum d L
  have ad : Admissible L q := canonical_admissible _ _ _ can
  have head4 : wordPrefix (nextColumns q L) 4=[4,9,15,1] :=
    congrArg (List.take 4) head
  have fifth : nextColumns q L 4=1+5*h :=
    congrArg (fun xs : List Nat => xs.getD 4 0) head
  obtain ⟨source4,low4,far4⟩ :=
    four_nine_fifteen_one_nongrowing_ports q L ad (by omega) zero head4
  have cell := accepted241710Ten[ng_cell] q L 4 1 0 (1+5*h)
    ad (by omega) zero low4 far4 fifth
  obtain ⟨source5,_far5,_low5⟩ := accepted241710Ten[ng_old_inverse]
    (q 4) 1 0 (1+5*h) (carry q 5) (carry q (L-5)) cell
    (by omega) (by omega) (by omega) (by decide)
  have value5 : q 4=2*h := by
    rcases (show h=0 ∨ h=1 by omega) with rfl | rfl <;>
      simpa using source5
  have source : wordPrefix q 5=[2,4,17,10,2*h] := by
    change wordPrefix q 4 ++ [q 4]=[2,4,17,10,2*h]
    rw [source4,value5]
  exact actual_two_four_seventeen_ten_low_fifth_impossible t L h d room hbit can source

end Direct196Overflow.BTwoFourSeventeenTenFifthObstruction
#print axioms Direct196Overflow.BTwoFourSeventeenTenFifthObstruction.actual_one_two_eight_fifteen_zero_impossible
#print axioms Direct196Overflow.BTwoFourSeventeenTenFifthObstruction.actual_two_four_seventeen_ten_low_fifth_impossible
#print axioms Direct196Overflow.BTwoFourSeventeenTenFifthObstruction.actual_nongrowing_to_four_nine_fifteen_one_low_fifth_impossible
