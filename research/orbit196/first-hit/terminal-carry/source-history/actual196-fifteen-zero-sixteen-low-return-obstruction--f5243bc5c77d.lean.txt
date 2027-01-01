import Lean
import P196.Actual196FifteenZeroSixteenLowReturnObstruction

/-!
A fifth-column lower bound for an actual residual of the connected
high-fourth, upper-fifth ancestry. Existing actual-head-one transport and
growing carry balances are imported unchanged.
-/
namespace Actual196OneEightFourteenFourteenFifthBound

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization Agent124.FastPred
open SevenColumn (OverflowTail NoOverflow)
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowFourStepMode

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem growing_fifth_lower
    (F : Nat) (s : List Nat)
    (h : OverflowTail [8,14,14,F] s 10 1 1) : 6≤F := by
  obtain ⟨A,u,s1,_hs0,hA,hu,hy0,he0,tail0⟩ := overflow_uncons h
  obtain ⟨B,v,s2,_hs1,hB,hv,hy1,he1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,w,s3,_hs2,hC,hw,hy2,he2,tail2⟩ := overflow_uncons tail1
  obtain ⟨D,z,_s4,_hs3,_hD,hz,hy3,he3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨hAeq,hAlow⟩ := growing_source_balance 1 7 1 A u v
    (by decide) (by decide) (by decide) hA hu hv hy0 he0 hy1
  rw [hAeq] at hy1
  rw [hAlow,hAeq] at he1
  obtain ⟨hBeq,hBlow⟩ := growing_source_balance 7 7 u B v w
    (by decide) (by decide) hu hB hv hw hy1 he1 hy2
  rw [hBeq] at hy2
  rw [hAlow,hBlow,hBeq] at he2
  obtain ⟨hCeq,hClow⟩ := growing_source_balance 7 7 v C w z
    (by decide) (by decide) hv hC hw hz hy2 he2 hy3
  rw [hCeq] at hy3
  rw [hAlow,hBlow,hClow,hCeq] at he3
  have hbound := growing_output_bounds 7 w F D z hw hz hy3 he3
  omega

theorem actual_one_eight_fourteen_fourteen_fifth_lower
    (t L F : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5=[1,8,14,14,F]) : 6≤F := by
  have h1 : columnSum d L 1=8 :=
    congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h3 : columnSum d L 3=14 :=
    congrArg (fun xs : List Nat => xs.getD 3 0) hp
  have hL6 : 6≤L := by
    by_cases hlarge : 6≤L
    · exact hlarge
    · have hfive : L=5 := by omega
      have hreflection := columnSum_symmetric d L 1 (by omega)
      have hindex : L-1-1=3 := by omega
      rw [hindex] at hreflection
      omega
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead : columnSum d L 0=1 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) hp
  obtain ⟨e,K,he,hwidth,hmap,hgrow⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K=L at hwidth
  change DecimalDigits.carry q K=1 at hgrow
  have hKL : K+1=L := by simpa [nextWidth,hgrow] using hwidth
  have hK : 5≤K := by omega
  have hip := ((kOneReturnAccepted% image_five) q K L d hL hmap).trans hp
  have hframe := (kOneReturnAccepted% growing_five_frame)
    1 8 14 14 F (by decide) (by decide) q K ha hK hgrow hip
  exact growing_fifth_lower F _ hframe.2

end Actual196OneEightFourteenFourteenFifthBound

#print axioms Actual196OneEightFourteenFourteenFifthBound.actual_one_eight_fourteen_fourteen_fifth_lower
