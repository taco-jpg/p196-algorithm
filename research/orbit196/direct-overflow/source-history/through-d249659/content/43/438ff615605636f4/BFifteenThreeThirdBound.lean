import P196.Direct196Overflow.BSixNineThirdImprovement

/-! Source research: a general third-column bound on actual [15,3] rows.
The accepted [7,11] bound is applied to the SAME canonical predecessor.
The width-four reflection corner is included. No additional clock,
fourth-column, or history hypothesis is used.
-/
namespace Direct196Overflow.BFifteenThreeThirdBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow lowDigit)
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceNineReturnSlice
  (nongrowing_uncons prefix_two prefix_three image_three nongrowing_prefix
   actual_width_four_positive forward_head_gt_ten_nongrowing)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

/-- Every actual canonical row starting [15,3], with own width at least
four, has third column at most eight. Later columns remain arbitrary. -/
theorem actual_fifteen_three_third_le_eight
    (t n : Nat) (d : Nat → Nat) (room : 4 ≤ n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 2 = [15,3]) :
    columnSum d n 2 ≤ 8 := by
  have d0 : columnSum d n 0=15 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=3 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have ad : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  by_cases wide : 5≤n
  · have head3 : wordPrefix (columnSum d n) 3=[15,3,columnSum d n 2] := by
      rw [prefix_three,d0,d1]
    have clock := actual_width_four_positive t n d room can
    obtain ⟨e,K,canK,nextK,mapK⟩ :=
      ZeroGapASecondActual.previous_columns t n d clock can
    let q := columnSum e K
    have adK : Admissible K q := canonical_admissible _ _ _ canK
    change nextWidth q K=n at nextK
    have image := (image_three q K n d (by omega) mapK).trans head3
    have y0 : nextColumns q K 0=15 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) image
    have zero : carry q K=0 := forward_head_gt_ten_nongrowing q K adK (by omega)
    have Kn : K=n := by simpa [nextWidth,zero] using nextK
    have ng := nongrowing_prefix q K 3 [15,3,columnSum d n 2]
      adK (by omega) zero image
    obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons ng
    obtain ⟨af,xf,_⟩ := nongrowing_inverse_unique 15 A 0 0 x
      (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
    have A7 : A=7 := by simpa using af
    have x1 : x=1 := by simpa using xf
    have lowA : SevenColumn.carry A 0=0 := by rw [A7]; decide
    rw [lowA,x1] at tail0
    obtain ⟨B,y,_s2,hs1,hB,hy,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
    obtain ⟨bf,yf,_⟩ := nongrowing_inverse_unique 3 B 0 1 y
      (by decide) (by decide) (by decide) hB (by decide) hy hy1 hv1
    have B11 : B=11 := by simpa using bf
    have y1 : y=1 := by simpa using yf
    have lowB : SevenColumn.carry B 0=1 := by rw [B11]; decide
    rw [lowB,y1] at tail1
    obtain ⟨C,z,_s3,hs2,hC,hz,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    cases tail2
    have source : wordPrefix q 3=[7,11,C] := by rw [hs0,hs1,hs2,A7,B11]
    have e0 : columnSum e K 0=7 := congrArg (fun xs : List Nat => xs.getD 0 0) source
    have e1 : columnSum e K 1=11 := congrArg (fun xs : List Nat => xs.getD 1 0) source
    have e2 : columnSum e K 2=C := congrArg (fun xs : List Nat => xs.getD 2 0) source
    have pair : wordPrefix (columnSum e K) 2=[7,11] := by rw [prefix_two,e0,e1]
    have bound :=
      _root_.Direct196Overflow.BSixNineThirdImprovement.actual_seven_eleven_third_le_thirteen
        (t-1) K e (by omega) canK pair
    have Csmall : C≤13 := by omega
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  · have n4 : n=4 := by omega
    have reflected := ad.2.2.2.1 1 (by omega)
    rw [show n-1-1=2 by omega,d1] at reflected
    omega

#print axioms Direct196Overflow.BFifteenThreeThirdBound.actual_fifteen_three_third_le_eight
end Direct196Overflow.BFifteenThreeThirdBound
