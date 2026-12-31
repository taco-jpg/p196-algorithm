import P196.Actual196TwoFourteenOuterBoundary

/-! SOURCE_ONLY_UNCOMPILED. A uniform actual [6,9] third-column bound.
This consumes the existing actual [3,4,v>=12] exclusion and public canonical
and transducer utilities. No fourth-column or age premise is added.
The scalar witness explains why bound12 does not follow from local growing
ports alone. No actual196 occurrence is asserted for that witness.
-/
namespace Direct196Overflow.BSixNineThirdBound
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenZeroReturn
  (actual_width_four_positive prefix_two short_forward_nongrowing)
open Actual196FourteenSourceNineReturnSlice
  (nongrowing_uncons overflow_uncons prefix_three image_three nongrowing_prefix)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem local_thirteen_ports :
    SevenColumn.carry 15 0 = 1 ∧
    9 = lowDigit 3 1 + lowDigit 15 0 ∧
    SevenColumn.carry 3 1 = 0 ∧
    SevenColumn.carry 9 1 = 1 ∧
    13 = lowDigit 9 0 + lowDigit 3 1 := by decide

private theorem six_nine_growing_bound
    (v : Nat) (s : List Nat)
    (h : OverflowTail [9,v] s 15 1 1) : v ≤ 13 := by
  obtain ⟨A,z,_s1,_hs1,hA,hz,hy,hv,tail1⟩ := overflow_uncons h
  obtain ⟨r,hr,hreverse⟩ := tail1.outer_carry
  obtain ⟨hAform,hlow⟩ := growing_source_balance 6 3 1 A z r
    (by decide) (by decide) (by decide) hA hz hr hy hv hreverse
  rw [hlow,hAform] at tail1
  obtain ⟨C,w,_s2,_hs2,_hC,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have bounds := growing_output_bounds 3 z v C w hz hw hy2 hv2
  exact bounds.2

private theorem six_nine_nongrowing_profile
    (v : Nat) (s : List Nat) (h : NoOverflow [6,9,v] s 0 0) :
    ∃ C, s = [3,4,C] ∧ (C < 12 → v ≤ 9) := by
  obtain ⟨A,x,_s1,hs0,hA,hx,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨hfirst,hport,_hlow⟩ := nongrowing_inverse_unique 6 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx hy0 hv0
  have hA3 : A = 3 := by simpa using hfirst
  have hx0 : x = 0 := by simpa using hport
  have lowA : SevenColumn.carry A 0 = 0 := by rw [hA3]; decide
  rw [lowA,hx0] at tail0
  obtain ⟨B,y,_s2,hs1,_hB,hy,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  have second : B = 4 ∧ y = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
    omega
  obtain ⟨hB4,hy1port⟩ := second
  have lowB : SevenColumn.carry B 0 = 0 := by rw [hB4]; decide
  rw [lowB,hy1port] at tail1
  obtain ⟨C,z,_s3,hs2,hC,hz,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  cases tail2
  refine ⟨C,by rw [hs0,hs1,hs2,hA3,hB4],?_⟩
  intro small
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
  omega

/-- The later columns are arbitrary. The nongrowing branch uses the SAME
actual predecessor in the established high-third [3,4] exclusion. -/
theorem actual_six_nine_third_le_thirteen
    (t n : Nat) (d : Nat → Nat) (room : 5 ≤ n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 2 = [6,9]) :
    columnSum d n 2 ≤ 13 := by
  by_cases excess : columnSum d n 2 ≤ 13
  · exact excess
  apply False.elim
  have h0 : columnSum d n 0 = 6 := congrArg (fun xs : List Nat => xs.getD 0 0) head
  have h1 : columnSum d n 1 = 9 := congrArg (fun xs : List Nat => xs.getD 1 0) head
  have head3 : wordPrefix (columnSum d n) 3 = [6,9,columnSum d n 2] := by
    rw [prefix_three,h0,h1]
  have clock := actual_width_four_positive t n d (by omega) can
  obtain ⟨e,K,canK,nextK,mapK⟩ := ZeroGapASecondActual.previous_columns t n d clock can
  let q := columnSum e K
  have adm : Admissible K q := canonical_admissible _ _ _ canK
  change nextWidth q K = n at nextK
  have maxwidth : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have width : 3 ≤ K := by omega
  have image := (image_three q K n d (by omega) mapK).trans head3
  have nogrow : ∀ s, OverflowTail [9,columnSum d n 2] s 15 1 1 → False := by
    intro s h
    have b := six_nine_growing_bound (columnSum d n 2) s h
    omega
  have zero := short_forward_nongrowing 6 [9,columnSum d n 2]
    (by decide) (by decide) nogrow q K adm (by change 3 ≤ K; exact width) image
  have Kn : K = n := by simpa [nextWidth,zero] using nextK
  have ng := nongrowing_prefix q K 3 [6,9,columnSum d n 2] adm width zero image
  obtain ⟨C,source,bound⟩ := six_nine_nongrowing_profile (columnSum d n 2) _ ng
  have large : 12 ≤ C := by
    by_cases small : 12 ≤ C
    · exact small
    have b := bound (by omega)
    omega
  exact Actual196TwoFourteenOuterAncestry.actual_three_four_high_impossible
    (t-1) K C e (by omega) large canK source

#print axioms Direct196Overflow.BSixNineThirdBound.actual_six_nine_third_le_thirteen

end Direct196Overflow.BSixNineThirdBound
