import Lean
import P196.Direct196Overflow.BSixNineThirdBound
import P196.Direct196Overflow.BForbiddenEightTwoPair
import P196.Actual196FourteenSourceEighteenOneGrowing

/-! SOURCE_ONLY_UNCOMPILED. Strengthen actual [6,9] using the accepted
unrestricted [16,4] exclusion. The earlier [6,9] upper bound and its private
nongrowing profile are consumed directly, with no new proof credit for either.
The private name is the literal Lean 4.19 mkPrivateNameCore construction.
The stronger [7,11] bound and the [15,3,9] obstruction keep their own width
guards; the width-four source corner is discharged by canonical reflection.
-/
namespace Direct196Overflow.BSixNineThirdImprovement
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail lowDigit)
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceNineReturnSlice
  (nongrowing_uncons overflow_uncons prefix_two prefix_three prefix_four
   image_three image_four growing_four_frame nongrowing_prefix
   actual_width_four_positive forward_head_gt_ten_nongrowing)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

open Lean in
macro "acceptedSixNineNongrowingProfile" : term =>
  pure (mkIdent (mkPrivateNameCore `P196.Direct196Overflow.BSixNineThirdBound
    `Direct196Overflow.BSixNineThirdBound.six_nine_nongrowing_profile))

/-- Accepted [16,4] exclusion selects the high second-source bit on the
SAME growing predecessor. No current fourth-column value is assumed. -/
theorem actual_seven_eleven_third_le_thirteen
    (t n : Nat) (d : Nat → Nat) (room : 5 ≤ n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 2 = [7,11]) :
    columnSum d n 2 ≤ 13 := by
  have d0 : columnSum d n 0=7 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=11 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  obtain ⟨e,K,canK,nextK,mapK,one,widthK⟩ :=
    Actual196FourteenSourceEighteenOneGrowing.actual_seven_high_growing_predecessor
      t n 11 d room can d0 d1 (Or.inl rfl)
  let q := columnSum e K
  have adK : Admissible K q := canonical_admissible _ _ _ canK
  have head4 : wordPrefix (columnSum d n) 4 =
      [7,11,columnSum d n 2,columnSum d n 3] := by
    rw [prefix_four,d0,d1]
  have image := (image_four q K n d (by omega) mapK).trans head4
  obtain ⟨q0,tail⟩ := growing_four_frame 7 11 (columnSum d n 2)
    (columnSum d n 3) (by decide) (by decide) q K adK (by omega) one image
  obtain ⟨A,p,s1,hs0,hA,hp,hy0,hv0,tail1⟩ := overflow_uncons tail
  obtain ⟨r,hr,rev⟩ := tail1.outer_carry
  obtain ⟨Aform,lowA⟩ := growing_source_balance 7 4 1 A p r
    (by decide) (by decide) (by decide) hA hp hr hy0 hv0 rev
  have q1 : q 1=A := by
    have h := congrArg (fun xs : List Nat => xs.getD 0 0) hs0
    change q 1=A at h
    exact h
  have p1 : p=1 := by
    by_cases yes : p=1
    · exact yes
    have p0 : p=0 := by omega
    have A4 : A=4 := by omega
    have bad : wordPrefix (columnSum e K) 2=[16,4] := by
      change wordPrefix q 2=[16,4]
      rw [prefix_two,q0,q1,A4]
    exact False.elim
      (_root_.Direct196Overflow.BForbiddenEightTwoPair.actual_sixteen_four_impossible
        (t-1) K e (by omega) canK bad)
  have A13 : A=13 := by omega
  obtain ⟨B,z,_s2,_hs1,_hB,hz,_hy1,hv1,_tail2⟩ := overflow_uncons tail1
  simp only [A13,SevenColumn.carry,SevenColumn.lowDigit] at hv1
  omega

/-- The own-width-four corner is impossible by reflection. At larger
width the unique actual nongrowing source is [7,11,14], now excluded. -/
theorem actual_fifteen_three_nine_impossible
    (t n : Nat) (d : Nat → Nat) (room : 4 ≤ n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[15,3,9]) : False := by
  have d0 : columnSum d n 0=15 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=3 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have d2 : columnSum d n 2=9 := congrArg (fun xs : List Nat => xs.getD 2 0) head
  have ad : Admissible n (columnSum d n) := canonical_admissible _ _ _ can
  have room5 : 5≤n := by
    by_cases wide : 5≤n
    · exact wide
    have n4 : n=4 := by omega
    have reflected := ad.2.2.2.1 1 (by omega)
    rw [show n-1-1=2 by omega,d1,d2] at reflected
    omega
  have clock := actual_width_four_positive t n d room can
  obtain ⟨e,K,canK,nextK,mapK⟩ := ZeroGapASecondActual.previous_columns t n d clock can
  let q := columnSum e K
  have adK : Admissible K q := canonical_admissible _ _ _ canK
  change nextWidth q K=n at nextK
  have image := (image_three q K n d (by omega) mapK).trans head
  have y0 : nextColumns q K 0=15 := congrArg (fun xs : List Nat => xs.getD 0 0) image
  have zero : carry q K=0 := forward_head_gt_ten_nongrowing q K adK (by omega)
  have Kn : K=n := by simpa [nextWidth,zero] using nextK
  have ng := nongrowing_prefix q K 3 [15,3,9] adK (by omega) zero image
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
  have C14 : C=14 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  cases tail2
  have source : wordPrefix q 3=[7,11,14] := by rw [hs0,hs1,hs2,A7,B11,C14]
  have e0 : columnSum e K 0=7 := congrArg (fun xs : List Nat => xs.getD 0 0) source
  have e1 : columnSum e K 1=11 := congrArg (fun xs : List Nat => xs.getD 1 0) source
  have e2 : columnSum e K 2=14 := congrArg (fun xs : List Nat => xs.getD 2 0) source
  have pair : wordPrefix (columnSum e K) 2=[7,11] := by rw [prefix_two,e0,e1]
  have bound := actual_seven_eleven_third_le_thirteen (t-1) K e (by omega) canK pair
  omega

/-- The earlier verified bound13 is strengthened using actual ancestry,
not the scalar growing relation alone. Later columns remain arbitrary. -/
theorem actual_six_nine_third_le_twelve
    (t n : Nat) (d : Nat → Nat) (room : 5 ≤ n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 2=[6,9]) :
    columnSum d n 2 ≤ 12 := by
  have old := _root_.Direct196Overflow.BSixNineThirdBound.actual_six_nine_third_le_thirteen
    t n d room can head
  by_cases done : columnSum d n 2≤12
  · exact done
  have d2 : columnSum d n 2=13 := by omega
  have d0 : columnSum d n 0=6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have d1 : columnSum d n 1=9 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have head3 : wordPrefix (columnSum d n) 3=[6,9,13] := by rw [prefix_three,d0,d1,d2]
  have clock := actual_width_four_positive t n d (by omega) can
  obtain ⟨e,K,canK,nextK,mapK⟩ := ZeroGapASecondActual.previous_columns t n d clock can
  let q := columnSum e K
  have adK : Admissible K q := canonical_admissible _ _ _ canK
  change nextWidth q K=n at nextK
  have maxwidth : nextWidth q K≤K+1 := by unfold nextWidth; split <;> omega
  have roomK : 4≤K := by omega
  have image3 := (image_three q K n d (by omega) mapK).trans head3
  apply False.elim
  by_cases zero : carry q K=0
  · have Kn : K=n := by simpa [nextWidth,zero] using nextK
    have ng := nongrowing_prefix q K 3 [6,9,13] adK (by omega) zero image3
    obtain ⟨C,source,bound⟩ := acceptedSixNineNongrowingProfile 13 _ ng
    have large : 12≤C := by
      by_cases big : 12≤C
      · exact big
      have impossible := bound (by omega)
      omega
    exact Actual196TwoFourteenOuterAncestry.actual_three_four_high_impossible
      (t-1) K C e (by omega) large canK source
  · have cb := DecimalDigits.carry_bounded q K adK.2.2.1 K (Nat.le_refl K)
    have one : carry q K=1 := by omega
    have head4 : wordPrefix (columnSum d n) 4=[6,9,13,columnSum d n 3] := by
      rw [prefix_four,d0,d1,d2]
    have image4 := (image_four q K n d (by omega) mapK).trans head4
    obtain ⟨q0,tail⟩ := growing_four_frame 6 9 13 (columnSum d n 3)
      (by decide) (by decide) q K adK roomK one image4
    obtain ⟨A,p,s1,hs0,hA,hp,hy0,hv0,tail1⟩ := overflow_uncons tail
    obtain ⟨r,hr,rev⟩ := tail1.outer_carry
    obtain ⟨Aform,lowA⟩ := growing_source_balance 6 3 1 A p r
      (by decide) (by decide) (by decide) hA hp hr hy0 hv0 rev
    obtain ⟨B,z,s2,hs1,hB,hz,hy1,hv1,_tail2⟩ := overflow_uncons tail1
    have selected : A=3 ∧ B=9 := by
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1 lowA
      rcases (show p=0 ∨ p=1 by omega) with p0 | p1
      · have A3 : A=3 := by omega
        simp only [A3] at hy1 hv1 lowA
        constructor
        · exact A3
        · omega
      · have A12 : A=12 := by omega
        simp only [A12] at hy1 hv1 lowA
        omega
    have shape : segment q 1 3=A::B::s2 := by rw [hs0,hs1]
    have q1 : q 1=A := by
      have h := congrArg (fun xs : List Nat => xs.getD 0 0) shape
      change q 1=A at h
      exact h
    have q2 : q 2=B := by
      have h := congrArg (fun xs : List Nat => xs.getD 1 0) shape
      change q 2=B at h
      exact h
    have bad : wordPrefix (columnSum e K) 3=[15,3,9] := by
      change wordPrefix q 3=[15,3,9]
      rw [prefix_three,q0,q1,q2,selected.1,selected.2]
    exact actual_fifteen_three_nine_impossible (t-1) K e roomK canK bad

#print axioms Direct196Overflow.BSixNineThirdImprovement.actual_seven_eleven_third_le_thirteen
#print axioms Direct196Overflow.BSixNineThirdImprovement.actual_fifteen_three_nine_impossible
#print axioms Direct196Overflow.BSixNineThirdImprovement.actual_six_nine_third_le_twelve
end Direct196Overflow.BSixNineThirdImprovement
