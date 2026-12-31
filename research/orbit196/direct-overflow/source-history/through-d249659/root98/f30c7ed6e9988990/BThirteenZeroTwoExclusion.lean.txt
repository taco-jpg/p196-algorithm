import Lean
import P196.Direct196Overflow.BSixteenSixteenReturn

/-!
New actual-orbit exclusions on the remaining growing1302 arm of the accepted
44 return. At supplied own width at least4 the SAME nongrowing ancestry is
1302 -> 6100 -> 350. The last nongrowing source begins112 and is excluded by
the existing accepted actual_one_twelve_impossible supplier. Its third value
is not needed for the contradiction. No new clock, fourth-column, or history
premise is imposed. General accepted helpers below are direct private-name
aliases, not copied or independently reproved results. This source remains
research until the separate native receipts record all required gates.
-/
namespace Direct196Overflow.BThirteenZeroTwoExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow OverflowCarryNormalization
open SevenColumn (NoOverflow OverflowTail lowDigit)
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
  (growing_output_bounds growing_source_balance)
open Actual196FourteenSourceNineReturnSlice
  (nongrowing_uncons overflow_uncons prefix_three short_forward_nongrowing
   actual_width_four_positive forward_head_gt_ten_nongrowing)
open Actual196FourteenSourceEighteenZeroReturn (prefix_two)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

open Lean in
macro "accepted1302ActualNg" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixteenSixteenReturn
    `Direct196Overflow.BSixteenSixteenReturn.actual_nongrowing_relation))

open Lean in
macro "accepted1302ZeroHigh" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Direct196Overflow.BSixteenSixteenReturn
    `Direct196Overflow.BSixteenSixteenReturn.zero_high_one_source))

open Lean in
macro "accepted1302ZeroPorts" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Actual196TwoFourteenOuterOneZeroFixedSourceNext
    `Actual196TwoFourteenOuterOneZero.zero_zero_ports))

open Lean in
macro "accepted1302OneTwelve" : term =>
  pure (mkIdent (mkPrivateNameCore
    `P196.Actual196TwoFourteenOuterOneZeroCorrelation
    `Actual196TwoFourteenOuterOneZero.actual_one_twelve_impossible))

private theorem growing_positive_difference_zero_impossible
    (A B : Nat) (s : List Nat) (positive : 2≤B) (bound : B≤8)
    (tail : OverflowTail [A+B,0] s (A+9) 1 1) : False := by
  obtain ⟨a,z,_r,_source,ha,hz,reverse,emission,rest⟩ := overflow_uncons tail
  obtain ⟨b,w,_r2,_source2,_hb,hw,reverse2,emission2,_rest2⟩ :=
    overflow_uncons rest
  obtain ⟨aEq,low⟩ := growing_source_balance A B 1 a z w
    (by omega) bound (by decide) ha hz hw reverse emission reverse2
  rw [low,aEq] at emission2
  rw [aEq] at reverse2
  have bounds := growing_output_bounds B z 0 b w hz hw reverse2 emission2
  omega

private theorem three_five_zero_nongrowing_prefix
    (s : List Nat) (tail : NoOverflow [3,5,0] s 0 0) :
    s.take 2=[1,12] := by
  obtain ⟨A,x,_s1,sourceA,hA,hx,reverseA,emissionA,restA⟩ :=
    nongrowing_uncons tail
  obtain ⟨aEq,farA,lowA⟩ := nongrowing_inverse_unique 3 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx reverseA emissionA
  have A1 : A=1 := by simpa using aEq
  have x1 : x=1 := by simpa using farA
  rw [lowA,x1] at restA
  obtain ⟨B,y,_s2,sourceB,hB,hy,reverseB,emissionB,_restB⟩ :=
    nongrowing_uncons restA
  obtain ⟨bEq,_farB,_lowB⟩ := nongrowing_inverse_unique 5 B 0 1 y
    (by decide) (by decide) (by decide) hB (by decide) hy reverseB emissionB
  have B12 : B=12 := by simpa using bEq
  rw [sourceA,sourceB,A1,B12]
  rfl

private theorem six_ten_zero_nongrowing_source
    (s : List Nat) (tail : NoOverflow [6,10,0] s 0 0) :
    s=[3,5,0] := by
  obtain ⟨A,x,_s1,sourceA,hA,hx,reverseA,emissionA,restA⟩ :=
    nongrowing_uncons tail
  obtain ⟨aEq,farA,lowA⟩ := nongrowing_inverse_unique 6 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx reverseA emissionA
  have A3 : A=3 := by simpa using aEq
  have x0 : x=0 := by simpa using farA
  rw [lowA,x0] at restA
  obtain ⟨B,y,_s2,sourceB,hB,hy,reverseB,emissionB,restB⟩ :=
    nongrowing_uncons restA
  obtain ⟨bEq,farB,lowB⟩ := nongrowing_inverse_unique 10 B 0 0 y
    (by decide) (by decide) (by decide) hB (by decide) hy reverseB emissionB
  have B5 : B=5 := by simpa using bEq
  have y0 : y=0 := by simpa using farB
  rw [lowB,y0] at restB
  obtain ⟨C,z,_s3,sourceC,hC,hz,reverseC,emissionC,restC⟩ :=
    nongrowing_uncons restB
  obtain ⟨C0,_z0,_lowC⟩ := accepted1302ZeroPorts C z hC hz reverseC emissionC
  cases restC
  rw [sourceA,sourceB,sourceC,A3,B5,C0]

private theorem thirteen_zero_two_nongrowing_source
    (s : List Nat) (tail : NoOverflow [13,0,2] s 0 0) :
    s=[6,10,0] := by
  obtain ⟨A,x,_s1,sourceA,hA,hx,reverseA,emissionA,restA⟩ :=
    nongrowing_uncons tail
  obtain ⟨aEq,farA,lowA⟩ := nongrowing_inverse_unique 13 A 0 0 x
    (by decide) (by decide) (by decide) hA (by decide) hx reverseA emissionA
  have A6 : A=6 := by simpa using aEq
  have x1 : x=1 := by simpa using farA
  rw [lowA,x1] at restA
  obtain ⟨B,y,_s2,sourceB,hB,hy,reverseB,emissionB,restB⟩ :=
    nongrowing_uncons restA
  have B10 : B=10 := accepted1302ZeroHigh B y hB hy reverseB emissionB
  have y0 : y=0 := by
    rw [B10] at emissionB
    simp only [SevenColumn.lowDigit] at emissionB
    omega
  have lowB : SevenColumn.carry B 0=1 := by rw [B10]; rfl
  rw [lowB,y0] at restB
  obtain ⟨C,z,_s3,sourceC,hC,hz,reverseC,emissionC,restC⟩ :=
    nongrowing_uncons restB
  obtain ⟨cEq,_farC,_lowC⟩ := nongrowing_inverse_unique 2 C 1 0 z
    (by decide) (by decide) (by decide) hC (by decide) hz reverseC emissionC
  have C0 : C=0 := by simpa using cEq
  cases restC
  rw [sourceA,sourceB,sourceC,A6,B10,C0]

/-- Growing350 is excluded by its third zero. Its SAME nongrowing ancestor
begins112, where the accepted actual one-twelve obstruction applies. -/
theorem actual_three_five_zero_impossible
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[3,5,0]) : False := by
  have mode : ∀ q K,Admissible K q → 3≤K →
      wordPrefix (nextColumns q K) 3=[3,5,0] → carry q K=0 := by
    intro q K ad fit image
    exact short_forward_nongrowing 3 [5,0] (by decide) (by decide)
      (fun s h => growing_positive_difference_zero_impossible 3 2 s
        (by decide) (by decide) h) q K ad (by change 3≤K; exact fit) image
  obtain ⟨e,K,canK,width,_next,_map,_zero,ng⟩ :=
    accepted1302ActualNg t n 3 5 0 d room can head mode
  have source := three_five_zero_nongrowing_prefix _ ng
  change [columnSum e K 0,columnSum e K 1]=[1,12] at source
  have firstTwo : wordPrefix (columnSum e K) 2=[1,12] := by
    simpa only [prefix_two] using source
  have clock := actual_width_four_positive (t-1) K e (by omega) canK
  exact accepted1302OneTwelve (t-1) K e clock (by omega) canK firstTwo

/-- The SAME earlier350 row retains the supplied width; no additional
clock or later-column assumption is required. -/
theorem actual_six_ten_zero_impossible
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[6,10,0]) : False := by
  have mode : ∀ q K,Admissible K q → 3≤K →
      wordPrefix (nextColumns q K) 3=[6,10,0] → carry q K=0 := by
    intro q K ad fit image
    exact short_forward_nongrowing 6 [10,0] (by decide) (by decide)
      (fun s h => growing_positive_difference_zero_impossible 6 4 s
        (by decide) (by decide) h) q K ad (by change 3≤K; exact fit) image
  obtain ⟨e,K,canK,width,_next,_map,_zero,ng⟩ :=
    accepted1302ActualNg t n 6 10 0 d room can head mode
  exact actual_three_five_zero_impossible (t-1) K e (by omega) canK
    (six_ten_zero_nongrowing_source _ ng)

/-- Exclude only the1302 growing-source alternative retained by the44
return, by its own actual predecessor chain and own width at least four. -/
theorem actual_thirteen_zero_two_impossible
    (t n : Nat) (d : Nat → Nat) (room : 4≤n)
    (can : Canonical (orbit 196 t) d n)
    (head : wordPrefix (columnSum d n) 3=[13,0,2]) : False := by
  have mode : ∀ q K,Admissible K q → 3≤K →
      wordPrefix (nextColumns q K) 3=[13,0,2] → carry q K=0 := by
    intro q K ad fit image
    have first : nextColumns q K 0=13 :=
      congrArg (fun xs : List Nat => xs.getD 0 0) image
    exact forward_head_gt_ten_nongrowing q K ad (by omega)
  obtain ⟨e,K,canK,width,_next,_map,_zero,ng⟩ :=
    accepted1302ActualNg t n 13 0 2 d room can head mode
  exact actual_six_ten_zero_impossible (t-1) K e (by omega) canK
    (thirteen_zero_two_nongrowing_source _ ng)

#print axioms actual_three_five_zero_impossible
#print axioms actual_six_ten_zero_impossible
#print axioms actual_thirteen_zero_two_impossible
end Direct196Overflow.BThirteenZeroTwoExclusion
