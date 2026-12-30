import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Actual196TwoFourteenPZeroAOneNineNineEleven

/-! SOURCE_ONLY_UNCOMPILED.
A fifth-column obstruction in the actual [4,14,14,15,15] branch.
The accepted actual [2,7,7] forced-growing history is reused, not reproved.
-/
namespace Direct196Overflow.BFourFourteenFourteenFifthObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow lowDigit OverflowTail)
open Actual196FourteenSourceNineReturnSlice
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
macro "accepted41414Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩
macro "accepted41414Nine[" n:ident "]" : term => do
  let supplier := `P196.Actual196TwoFourteenPZeroAOneNineNineEleven
  let space := `Actual196TwoFourteenPZeroAOne
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem two_seven_seven_fifth_growing_bound
    (b v : Nat) (bbit : b<2) (s : List Nat)
    (raw : OverflowTail [7,7,5+2*b,v] s 11 1 1) :
    v≤13+2*b := by
  obtain ⟨a,z,s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons raw
  obtain ⟨c,w,s2,_hs2,hc,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨d,r,s3,_hs3,hd,hr,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨f,u,s4,_hs4,_hf,hu,hy4,hv4,_tail4⟩ := overflow_uncons tail3
  obtain ⟨source1,low1⟩ := growing_source_balance 2 5 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy1 hv1 hy2
  rw [low1,source1] at hv2
  rw [source1] at hy2
  obtain ⟨source2,low2⟩ := growing_source_balance 5 2 z c w r
    (by decide) (by decide) hz hc hw hr hy2 hv2 hy3
  rw [low1,low2,source2] at hv3
  rw [source2] at hy3
  have emit3 : 2+(3+2*b)=lowDigit d w+lowDigit (2+9*w) r := by
    omega
  obtain ⟨source3,low3⟩ := growing_source_balance 2 (3+2*b) w d r u
    (by omega) (by omega) hw hd hr hu hy3 emit3 hy4
  rw [low1,low2,low3,source3] at hv4
  rw [source3] at hy4
  have bound := growing_output_bounds (3+2*b) r v f u hr hu hy4 hv4
  omega

theorem actual_two_seven_seven_fifth_bound
    (t L b v : Nat) (d : Nat → Nat)
    (room : 6≤L) (bbit : b<2)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[2,7,7,5+2*b,v]) :
    v≤13+2*b := by
  have clock := actual_width_five_three t L d (by omega) can
  have head3 : wordPrefix (columnSum d L) 3=[2,7,7] :=
    congrArg (List.take 3) head
  have head4 : wordPrefix (columnSum d L) 4=[2,7,7,5+2*b] :=
    congrArg (List.take 4) head
  have fifth : columnSum d L 4=v :=
    congrArg (fun xs : List Nat => xs.getD 4 0) head
  obtain ⟨x,K,canX,width,next,maps,one⟩ :=
    accepted41414Nine[actual_two_seven_seven_growing_predecessor]
      t L d (by omega) (by omega) can head3
  let q := columnSum x K
  have ad : Admissible K q := canonical_admissible _ _ _ canX
  change carry q K=1 at one
  have image4 : wordPrefix (nextColumns q K) 4=[2,7,7,5+2*b] :=
    (image_four q K L d (by omega) maps).trans head4
  have image5 : wordPrefix (nextColumns q K) 5=[2,7,7,5+2*b,v] := by
    change wordPrefix (nextColumns q K) 4 ++ [nextColumns q K 4]=
      [2,7,7,5+2*b,v]
    rw [image4,maps 4 (by omega),fifth]
  have frame := growing_prefix_frame 2 [7,7,5+2*b,v] q K ad
    (by change 5≤K; omega) one image5
  have raw : OverflowTail [7,7,5+2*b,v] (segment q 1 4) 11 1 1 := by
    simpa only [SevenColumn.overflowFirst] using frame.2
  exact two_seven_seven_fifth_growing_bound b v bbit _ raw

private theorem four_fourteen_growing_impossible
    (s : List Nat) (raw : OverflowTail [14,14,15] s 13 1 1) : False := by
  obtain ⟨a,z,s1,_hs1,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons raw
  have rest := Nat.mod_lt (a+1) (by decide : 0<10)
  rcases (show z=0 ∨ z=1 by omega) with rfl | rfl <;>
    simp only [SevenColumn.lowDigit] at hv <;> omega

theorem actual_four_fourteen_fourteen_fifteen_fifteen_impossible
    (t L : Nat) (d : Nat → Nat) (room : 6≤L)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[4,14,14,15,15]) : False := by
  have head4 : wordPrefix (columnSum d L) 4=[4,14,14,15] :=
    congrArg (List.take 4) head
  have mode : ∀ q K, Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[4,14,14,15] → carry q K=0 := by
    intro q K ad hK hp
    exact short_forward_nongrowing 4 [14,14,15] (by decide) (by decide)
      four_fourteen_growing_impossible q K ad (by change 4≤K; omega) hp
  obtain ⟨x,K,canX,width,_next,maps,zero,_raw⟩ :=
    actual_nongrowing_four_relation t L 4 14 14 15 d (by omega) can head4 mode
  subst K
  let q := columnSum x L
  have ad : Admissible L q := canonical_admissible _ _ _ canX
  change carry q L=0 at zero
  have y0 : nextColumns q L 0=4 :=
    (maps 0 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 0 0) head)
  have y1 : nextColumns q L 1=14 :=
    (maps 1 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 1 0) head)
  have y2 : nextColumns q L 2=14 :=
    (maps 2 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 2 0) head)
  have y3 : nextColumns q L 3=15 :=
    (maps 3 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 3 0) head)
  have y4 : nextColumns q L 4=15 :=
    (maps 4 (by omega)).trans (congrArg (fun xs : List Nat => xs.getD 4 0) head)
  have cell0 := accepted41414Ten[ng_cell] q L 0 0 0 4 ad
    (by omega) zero rfl (by simpa using zero) y0
  obtain ⟨h0,f1,l1⟩ := accepted41414Ten[ng_old_inverse]
    (q 0) 0 0 4 (carry q 1) (carry q (L-1)) cell0
    (by decide) (by decide) (by decide) (by decide)
  change q 0=2 at h0
  change carry q (L-1)=0 at f1
  change carry q 1=0 at l1
  have cell1 := accepted41414Ten[ng_cell] q L 1 0 0 14 ad
    (by omega) zero l1 f1 y1
  obtain ⟨h1,f2,l2⟩ := accepted41414Ten[ng_old_inverse]
    (q 1) 0 0 14 (carry q 2) (carry q (L-2)) cell1
    (by decide) (by decide) (by decide) (by decide)
  change q 1=7 at h1
  change carry q (L-2)=0 at f2
  change carry q 2=0 at l2
  have cell2 := accepted41414Ten[ng_cell] q L 2 0 0 14 ad
    (by omega) zero l2 f2 y2
  obtain ⟨h2,f3,l3⟩ := accepted41414Ten[ng_old_inverse]
    (q 2) 0 0 14 (carry q 3) (carry q (L-3)) cell2
    (by decide) (by decide) (by decide) (by decide)
  change q 2=7 at h2
  change carry q (L-3)=0 at f3
  change carry q 3=0 at l3
  have cell3 := accepted41414Ten[ng_cell] q L 3 0 0 15 ad
    (by omega) zero l3 f3 y3
  obtain ⟨h3,f4,l4⟩ := accepted41414Ten[ng_old_inverse]
    (q 3) 0 0 15 (carry q 4) (carry q (L-4)) cell3
    (by decide) (by decide) (by decide) (by decide)
  change q 3=7 at h3
  change carry q (L-4)=1 at f4
  change carry q 4=0 at l4
  have cell4 := accepted41414Ten[ng_cell] q L 4 0 1 15 ad
    (by omega) zero l4 f4 y4
  obtain ⟨h4,_f5,_l5⟩ := accepted41414Ten[ng_old_inverse]
    (q 4) 0 1 15 (carry q 5) (carry q (L-5)) cell4
    (by decide) (by decide) (by decide) (by decide)
  change q 4=17 at h4
  have source : wordPrefix q 5=[2,7,7,7,17] := by
    change wordPrefix q 4 ++ [q 4]=[2,7,7,7,17]
    rw [prefix_four,h0,h1,h2,h3,h4]
  have bound := actual_two_seven_seven_fifth_bound (t-1) L 1 17 x
    room (by decide) canX source
  omega

end Direct196Overflow.BFourFourteenFourteenFifthObstruction
#print axioms Direct196Overflow.BFourFourteenFourteenFifthObstruction.actual_two_seven_seven_fifth_bound
#print axioms Direct196Overflow.BFourFourteenFourteenFifthObstruction.actual_four_fourteen_fourteen_fifteen_fifteen_impossible
