import Lean
import P196.Direct196Overflow.BTenEighteenZeroNineReturn
import P196.Direct196Overflow.BTwoSixteenSmallThird

/-! SOURCE_ONLY_UNCOMPILED.
The low-fifth branches in the residual110 incoming history are excluded.
The neutral9 extra-fifth branch is deliberately retained by its caller.
-/
namespace Direct196Overflow.BFiveTwelveLowFifthObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (lowDigit OverflowTail)
open Actual196FourteenSourceNineReturnSlice
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_source_balance growing_output_bounds)
open Direct196Overflow.BTwoSixteenSmallThird
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

macro "accepted512Ten[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let space := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (space ++ n.getId))).raw⟩

private theorem twelve_four_cell_impossible
    (p z r a : Nat) (pbit : p<2) (zbit : z<2) (rbit : r<2)
    (bound : a<19) (reverse : SevenColumn.carry a r=z)
    (twelve : 12=lowDigit a p+lowDigit (3+9*p) z)
    (small : lowDigit a r≤4) : False := by
  have rem0 := Nat.mod_add_div a 10
  have rem1 := Nat.mod_add_div (a+1) 10
  have mod0 := Nat.mod_lt a (by decide : 0<10)
  have mod1 := Nat.mod_lt (a+1) (by decide : 0<10)
  rcases (show p=0 ∨ p=1 by omega) with rfl | rfl <;>
    rcases (show z=0 ∨ z=1 by omega) with rfl | rfl <;>
    rcases (show r=0 ∨ r=1 by omega) with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit,
      Nat.add_zero,Nat.zero_add,Nat.mul_zero,Nat.mul_one] at * <;> omega

private theorem five_twelve_bad_fifth_growing_impossible
    (b : Nat) (s : List Nat) (bbit : b<2)
    (raw : OverflowTail [12,10+5*b,12-10*b,4] s 14 1 1) : False := by
  obtain ⟨a,z,s1,_hs1,ha,hz,hy1,hv1,tail1⟩ := overflow_uncons raw
  obtain ⟨c,w,s2,_hs2,hc,hw,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨d,r,s3,_hs3,hd,hr,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨_f,u,_s4,_hs4,_hf,hu,hy4,hv4,_tail4⟩ := overflow_uncons tail3
  obtain ⟨source1,low1⟩ := growing_source_balance 5 7 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy1 hv1 hy2
  rw [low1,source1] at hv2
  rw [source1] at hy2
  have second : 7+(3+5*b)=lowDigit c z+lowDigit (7+9*z) w := by omega
  obtain ⟨source2,low2⟩ := growing_source_balance 7 (3+5*b) z c w r
    (by omega) (by omega) hz hc hw hr hy2 second hy3
  rw [low1,low2,source2] at hv3
  rw [source2] at hy3
  rw [low1,low2] at hv4
  rcases (show b=0 ∨ b=1 by omega) with rfl | rfl
  · have small : lowDigit d u≤4 := by omega
    exact twelve_four_cell_impossible w r u d hw hr hu hd hy4 hv3 small
  · have bound := growing_output_bounds 8 w 2 d r hw hr hy3 hv3
    omega

theorem actual_five_twelve_bad_low_fifth_impossible
    (t L b : Nat) (d : Nat → Nat) (room : 6≤L) (bbit : b<2)
    (can : Canonical (orbit 196 t) d L)
    (head : wordPrefix (columnSum d L) 5=[5,12,10+5*b,12-10*b,4]) : False := by
  have positive := actual_width_four_positive t L d (by omega) can
  have head4 : wordPrefix (columnSum d L) 4=[5,12,10+5*b,12-10*b] :=
    congrArg (List.take 4) head
  have fifth : columnSum d L 4=4 :=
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
  have image4 : wordPrefix (nextColumns q K) 4=[5,12,10+5*b,12-10*b] :=
    (image_four q K L d (by omega) maps).trans head4
  have image5 : wordPrefix (nextColumns q K) 5=[5,12,10+5*b,12-10*b,4] := by
    change wordPrefix (nextColumns q K) 4 ++ [nextColumns q K 4]=
      [5,12,10+5*b,12-10*b,4]
    rw [image4,maps 4 (by omega),fifth]
  by_cases zero : carry q K=0
  · have width : K=L := by simpa [nextWidth,zero] using next
    have y0 : nextColumns q K 0=5 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) image5
    have cell0 := accepted512Ten[ng_cell] q K 0 0 0 5 ad
      (by omega) zero rfl (by simpa using zero) y0
    obtain ⟨h0,f1,l1⟩ := accepted512Ten[ng_old_inverse]
      (q 0) 0 0 5 (carry q 1) (carry q (K-1)) cell0
      (by decide) (by decide) (by decide) (by decide)
    change q 0=2 at h0
    change carry q (K-1)=1 at f1
    change carry q 1=0 at l1
    have y1 : nextColumns q K 1=12 :=
      congrArg (fun xs : List Nat => xs.getD 1 0) image5
    have cell1 := accepted512Ten[ng_cell] q K 1 0 1 12 ad
      (by omega) zero l1 f1 y1
    obtain ⟨h1,f2,l2⟩ := accepted512Ten[ng_old_inverse]
      (q 1) 0 1 12 (carry q 2) (carry q (K-2)) cell1
      (by decide) (by decide) (by decide) (by decide)
    change q 1=16 at h1
    change carry q (K-2)=0 at f2
    change carry q 2=1 at l2
    have y2 : nextColumns q K 2=10+5*b :=
      congrArg (fun xs : List Nat => xs.getD 2 0) image5
    have cell2 := accepted512Ten[ng_cell] q K 2 1 0 (10+5*b) ad
      (by omega) zero l2 f2 y2
    obtain ⟨h2,_f3,_l3⟩ := accepted512Ten[ng_old_inverse]
      (q 2) 1 0 (10+5*b) (carry q 3) (carry q (K-3)) cell2
      (by omega) (by omega) (by omega) (by decide)
    have source2 : q 2=4+3*b := by
      rcases (show b=0 ∨ b=1 by omega) with rfl | rfl <;> omega
    have headX : wordPrefix q 3=[2,16,4+3*b] := by
      change [q 0,q 1,q 2]=[2,16,4+3*b]
      rw [h0,h1,source2]
    exact actual_two_sixteen_small_third_impossible
      (t-1) K (4+3*b) x (by omega) (by omega) (by omega) canX headX
  · have bound := carry_bounded q K ad.2.2.1 K (Nat.le_refl K)
    have one : carry q K=1 := by omega
    have frame := growing_prefix_frame 5 [12,10+5*b,12-10*b,4] q K ad
      sourceRoom one image5
    have raw : OverflowTail [12,10+5*b,12-10*b,4] (segment q 1 4) 14 1 1 := by
      simpa only [SevenColumn.overflowFirst] using frame.2
    exact five_twelve_bad_fifth_growing_impossible b _ bbit raw

end Direct196Overflow.BFiveTwelveLowFifthObstruction
#print axioms Direct196Overflow.BFiveTwelveLowFifthObstruction.actual_five_twelve_bad_low_fifth_impossible
