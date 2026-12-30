import P196.Actual196FourteenSourceEighteenOneGrowing

/-!
Continue the same actual residual sixteen-row through genuine nongrowing
predecessors. The initial first bit is forced to one; the terminal nine-or-
fourteen boundary and all original full-column maps remain explicit.
The private structural copies below are attributed unchanged utilities.
-/
namespace Actual196FourteenSourceEighteenOneGrowingContinuation

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceEighteenBranch
open Actual196FourteenSourceEighteenModes
open Actual196FourteenSourceEighteenRestriction
open Actual196FourteenSourceNineReturnSlice
open Actual196FourteenSourceEighteenOneGrowing

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

-- Exact two private utility copies from source 2d834bf813cbad17f23c2956366af5fed82485e2.
private theorem nongrowing_four_view
    (u v w x : Nat) (s : List Nat) (h : NoOverflow [u,v,w,x] s 0 0) :
    ∃ A B C D p q r z, s = [A,B,C,D] ∧
      A < 19 ∧ B < 19 ∧ C < 19 ∧ D < 19 ∧ p < 2 ∧ q < 2 ∧ r < 2 ∧ z < 2 ∧
      SevenColumn.carry A p = 0 ∧ u = lowDigit A 0 + lowDigit A p ∧
      SevenColumn.carry B q = p ∧
      v = lowDigit B (SevenColumn.carry A 0) + lowDigit B q ∧
      SevenColumn.carry C r = q ∧
      w = lowDigit C (SevenColumn.carry B (SevenColumn.carry A 0)) + lowDigit C r ∧
      SevenColumn.carry D z = r ∧
      x = lowDigit D (SevenColumn.carry C (SevenColumn.carry B (SevenColumn.carry A 0))) +
        lowDigit D z := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨D,z,_s4,hs3,hD,hz,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  cases tail3
  exact ⟨A,B,C,D,p,q,r,z,by rw [hs0,hs1,hs2,hs3],
    hA,hB,hC,hD,hp,hq,hr,hz,hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩

private theorem actual_nongrowing_four_relation
    (t L u v w x : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [u,v,w,x])
    (hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [u,v,w,x] →
      DecimalDigits.carry q K = 0) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [u,v,w,x] (wordPrefix (columnSum e K) 4) 0 0 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho := hmode q K ha hK hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,
    nongrowing_prefix q K 4 [u,v,w,x] ha hK ho hip⟩

/-- Each scalar case retains the terminal port through the complete relation. -/
theorem sixteen_source_nongrowing_shape
    (a b z : Nat) (ha : a < 2) (hb : b < 2) (hz : z < 2)
    (s : List Nat) (h : NoOverflow [16,4+9*a,8+9*b,1+9*z] s 0 0) :
    s = [8,2+4*a,4+4*b+10*a,10*b+(if a=0 then 5*z else 4*z)] := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  have hz01 : z = 0 ∨ z = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;>
    rcases hz01 with rfl | rfl
  · change NoOverflow [16,4,8,1] s 0 0 at h
    change s = [8,2,4,0]
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 16 4 8 1 s h
    change (A+p)/10 = 0 at hy0
    change 16 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 8 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 4 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 2 ∧ q = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 0 at hy2
    change 8 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 4 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 0 at hy3
    change 1 = (D+0)%10 + (D+n)%10 at hv3
    have hstage3 : D = 0 ∧ n = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact hs
  · change NoOverflow [16,4,8,10] s 0 0 at h
    change s = [8,2,4,5]
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 16 4 8 10 s h
    change (A+p)/10 = 0 at hy0
    change 16 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 8 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 4 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 2 ∧ q = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 0 at hy2
    change 8 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 4 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 0 at hy3
    change 10 = (D+0)%10 + (D+n)%10 at hv3
    have hstage3 : D = 5 ∧ n = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact hs
  · change NoOverflow [16,4,17,1] s 0 0 at h
    change s = [8,2,8,10]
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 16 4 17 1 s h
    change (A+p)/10 = 0 at hy0
    change 16 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 8 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 4 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 2 ∧ q = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 0 at hy2
    change 17 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 8 ∧ r = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 1 at hy3
    change 1 = (D+0)%10 + (D+n)%10 at hv3
    have hstage3 : D = 10 ∧ n = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact hs
  · change NoOverflow [16,4,17,10] s 0 0 at h
    change s = [8,2,8,15]
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 16 4 17 10 s h
    change (A+p)/10 = 0 at hy0
    change 16 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 8 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 4 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 2 ∧ q = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 0 at hy2
    change 17 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 8 ∧ r = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 1 at hy3
    change 10 = (D+0)%10 + (D+n)%10 at hv3
    have hstage3 : D = 15 ∧ n = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact hs
  · change NoOverflow [16,13,8,1] s 0 0 at h
    change s = [8,6,14,0]
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 16 13 8 1 s h
    change (A+p)/10 = 0 at hy0
    change 16 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 8 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 13 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 6 ∧ q = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 1 at hy2
    change 8 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 14 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 0 at hy3
    change 1 = (D+1)%10 + (D+n)%10 at hv3
    have hstage3 : D = 0 ∧ n = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact hs
  · change NoOverflow [16,13,8,10] s 0 0 at h
    change s = [8,6,14,4]
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 16 13 8 10 s h
    change (A+p)/10 = 0 at hy0
    change 16 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 8 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 13 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 6 ∧ q = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 1 at hy2
    change 8 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 14 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 0 at hy3
    change 10 = (D+1)%10 + (D+n)%10 at hv3
    have hstage3 : D = 4 ∧ n = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact hs
  · change NoOverflow [16,13,17,1] s 0 0 at h
    change s = [8,6,18,10]
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 16 13 17 1 s h
    change (A+p)/10 = 0 at hy0
    change 16 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 8 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 13 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 6 ∧ q = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 1 at hy2
    change 17 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 18 ∧ r = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 1 at hy3
    change 1 = (D+1)%10 + (D+n)%10 at hv3
    have hstage3 : D = 10 ∧ n = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact hs
  · change NoOverflow [16,13,17,10] s 0 0 at h
    change s = [8,6,18,14]
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 16 13 17 10 s h
    change (A+p)/10 = 0 at hy0
    change 16 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 8 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 13 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 6 ∧ q = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 1 at hy2
    change 17 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 18 ∧ r = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 1 at hy3
    change 10 = (D+1)%10 + (D+n)%10 at hv3
    have hstage3 : D = 14 ∧ n = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact hs

theorem eight_source_nongrowing_shape
    (a b z : Nat) (ha : a < 2) (hb : b < 2) (hz : z < 2)
    (s : List Nat) (h : NoOverflow [8,2+4*a,4+4*b+10*a,10*b+(if a=0 then 5*z else 4*z)] s 0 0) :
    s = [4,1+2*a,2+2*b+5*a,5*b+2*z] := by
  have ha01 : a = 0 ∨ a = 1 := by omega
  have hb01 : b = 0 ∨ b = 1 := by omega
  have hz01 : z = 0 ∨ z = 1 := by omega
  rcases ha01 with rfl | rfl <;> rcases hb01 with rfl | rfl <;>
    rcases hz01 with rfl | rfl
  · change NoOverflow [8,2,4,0] s 0 0 at h
    change s = [4,1,2,0]
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 8 2 4 0 s h
    change (A+p)/10 = 0 at hy0
    change 8 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 4 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 2 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 1 ∧ q = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 0 at hy2
    change 4 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 2 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 0 at hy3
    change 0 = (D+0)%10 + (D+n)%10 at hv3
    have hstage3 : D = 0 ∧ n = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact hs
  · change NoOverflow [8,2,4,5] s 0 0 at h
    change s = [4,1,2,2]
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 8 2 4 5 s h
    change (A+p)/10 = 0 at hy0
    change 8 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 4 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 2 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 1 ∧ q = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 0 at hy2
    change 4 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 2 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 0 at hy3
    change 5 = (D+0)%10 + (D+n)%10 at hv3
    have hstage3 : D = 2 ∧ n = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact hs
  · change NoOverflow [8,2,8,10] s 0 0 at h
    change s = [4,1,4,5]
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 8 2 8 10 s h
    change (A+p)/10 = 0 at hy0
    change 8 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 4 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 2 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 1 ∧ q = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 0 at hy2
    change 8 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 4 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 0 at hy3
    change 10 = (D+0)%10 + (D+n)%10 at hv3
    have hstage3 : D = 5 ∧ n = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact hs
  · change NoOverflow [8,2,8,15] s 0 0 at h
    change s = [4,1,4,7]
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 8 2 8 15 s h
    change (A+p)/10 = 0 at hy0
    change 8 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 4 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 2 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 1 ∧ q = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 0 at hy2
    change 8 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 4 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 0 at hy3
    change 15 = (D+0)%10 + (D+n)%10 at hv3
    have hstage3 : D = 7 ∧ n = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact hs
  · change NoOverflow [8,6,14,0] s 0 0 at h
    change s = [4,3,7,0]
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 8 6 14 0 s h
    change (A+p)/10 = 0 at hy0
    change 8 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 4 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 6 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 3 ∧ q = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 0 at hy2
    change 14 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 7 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 0 at hy3
    change 0 = (D+0)%10 + (D+n)%10 at hv3
    have hstage3 : D = 0 ∧ n = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact hs
  · change NoOverflow [8,6,14,4] s 0 0 at h
    change s = [4,3,7,2]
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 8 6 14 4 s h
    change (A+p)/10 = 0 at hy0
    change 8 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 4 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 6 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 3 ∧ q = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 0 at hy2
    change 14 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 7 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 0 at hy3
    change 4 = (D+0)%10 + (D+n)%10 at hv3
    have hstage3 : D = 2 ∧ n = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact hs
  · change NoOverflow [8,6,18,10] s 0 0 at h
    change s = [4,3,9,5]
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 8 6 18 10 s h
    change (A+p)/10 = 0 at hy0
    change 8 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 4 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 6 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 3 ∧ q = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 0 at hy2
    change 18 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 9 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 0 at hy3
    change 10 = (D+0)%10 + (D+n)%10 at hv3
    have hstage3 : D = 5 ∧ n = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact hs
  · change NoOverflow [8,6,18,14] s 0 0 at h
    change s = [4,3,9,7]
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 8 6 18 14 s h
    change (A+p)/10 = 0 at hy0
    change 8 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 4 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 6 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 3 ∧ q = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 0 at hy2
    change 18 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 9 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 0 at hy3
    change 14 = (D+0)%10 + (D+n)%10 at hv3
    have hstage3 : D = 7 ∧ n = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact hs

theorem four_one_nongrowing_cases
    (b z : Nat) (hb : b < 2) (hz : z < 2)
    (s : List Nat) (h : NoOverflow [4,1,2+2*b,5*b+2*z] s 0 0) :
    (b = 0 ∧ z = 1 ∧ s = [2,0,11,0]) ∨
      (b = 1 ∧ s = [2,0,12,2+z]) := by
  have hb01 : b = 0 ∨ b = 1 := by omega
  have hz01 : z = 0 ∨ z = 1 := by omega
  rcases hb01 with rfl | rfl <;> rcases hz01 with rfl | rfl
  · change NoOverflow [4,1,2,0] s 0 0 at h
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 4 1 2 0 s h
    change (A+p)/10 = 0 at hy0
    change 4 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 2 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 1 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 0 ∧ q = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 1 at hy2
    change 2 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 11 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 0 at hy3
    change 0 = (D+1)%10 + (D+n)%10 at hv3
    have hsum : D+n < 10 := by omega
    rw [Nat.mod_eq_of_lt hsum] at hv3
    have hD0 : D = 0 := by omega
    have hn0 : n = 0 := by omega
    rw [hD0,hn0] at hv3
    omega
  · change NoOverflow [4,1,2,2] s 0 0 at h
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 4 1 2 2 s h
    change (A+p)/10 = 0 at hy0
    change 4 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 2 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 1 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 0 ∧ q = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 1 at hy2
    change 2 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 11 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 0 at hy3
    change 2 = (D+1)%10 + (D+n)%10 at hv3
    have hstage3 : D = 0 ∧ n = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact Or.inl ⟨rfl,rfl,hs⟩
  · change NoOverflow [4,1,4,5] s 0 0 at h
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 4 1 4 5 s h
    change (A+p)/10 = 0 at hy0
    change 4 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 2 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 1 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 0 ∧ q = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 1 at hy2
    change 4 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 12 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 0 at hy3
    change 5 = (D+1)%10 + (D+n)%10 at hv3
    have hstage3 : D = 2 ∧ n = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact Or.inr ⟨rfl,hs⟩
  · change NoOverflow [4,1,4,7] s 0 0 at h
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 4 1 4 7 s h
    change (A+p)/10 = 0 at hy0
    change 4 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 2 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 1 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 0 ∧ q = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 1 at hy2
    change 4 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 12 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 0 at hy3
    change 7 = (D+1)%10 + (D+n)%10 at hv3
    have hstage3 : D = 3 ∧ n = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact Or.inr ⟨rfl,hs⟩

theorem two_zero_eleven_nongrowing_shape
    (s : List Nat) (h : NoOverflow [2,0,11,0] s 0 0) :
    s = [1,0,5,10] := by
  obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
    nongrowing_four_view 2 0 11 0 s h
  change (A+p)/10 = 0 at hy0
  change 2 = (A+0)%10 + (A+p)%10 at hv0
  have hstage0 : A = 1 ∧ p = 0 := by omega
  obtain ⟨rfl,rfl⟩ := hstage0
  change (B+q)/10 = 0 at hy1
  change 0 = (B+0)%10 + (B+q)%10 at hv1
  have hstage1 : B = 0 ∧ q = 0 := by omega
  obtain ⟨rfl,rfl⟩ := hstage1
  change (C+r)/10 = 0 at hy2
  change 11 = (C+0)%10 + (C+r)%10 at hv2
  have hstage2 : C = 5 ∧ r = 1 := by omega
  obtain ⟨rfl,rfl⟩ := hstage2
  change (D+n)/10 = 1 at hy3
  change 0 = (D+0)%10 + (D+n)%10 at hv3
  have hstage3 : D = 10 ∧ n = 0 := by omega
  obtain ⟨rfl,rfl⟩ := hstage3
  exact hs

theorem two_zero_twelve_nongrowing_shape
    (z : Nat) (hz : z < 2) (s : List Nat)
    (h : NoOverflow [2,0,12,2+z] s 0 0) : s = [1,0,6,1] := by
  have hz01 : z = 0 ∨ z = 1 := by omega
  rcases hz01 with rfl | rfl
  · change NoOverflow [2,0,12,2] s 0 0 at h
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 2 0 12 2 s h
    change (A+p)/10 = 0 at hy0
    change 2 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 1 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 0 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 0 ∧ q = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 0 at hy2
    change 12 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 6 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 0 at hy3
    change 2 = (D+0)%10 + (D+n)%10 at hv3
    have hstage3 : D = 1 ∧ n = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact hs
  · change NoOverflow [2,0,12,3] s 0 0 at h
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 2 0 12 3 s h
    change (A+p)/10 = 0 at hy0
    change 2 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 1 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 0 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 0 ∧ q = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 0 at hy2
    change 12 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 6 ∧ r = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 0 at hy3
    change 3 = (D+0)%10 + (D+n)%10 at hv3
    have hstage3 : D = 1 ∧ n = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact hs

/-- The exact nine-or-fourteen boundary is retained in the second arm. -/
theorem four_three_nongrowing_cases
    (b z : Nat) (hb : b < 2) (hz : z < 2)
    (s : List Nat) (h : NoOverflow [4,3,7+2*b,5*b+2*z] s 0 0) :
    (b = 0 ∧ s = [2,1,13,9+z]) ∨
      (b = 1 ∧ (s = [2,1,9,12+z] ∨ s = [2,1,14,12+z])) := by
  have hb01 : b = 0 ∨ b = 1 := by omega
  have hz01 : z = 0 ∨ z = 1 := by omega
  rcases hb01 with rfl | rfl <;> rcases hz01 with rfl | rfl
  · change NoOverflow [4,3,7,0] s 0 0 at h
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 4 3 7 0 s h
    change (A+p)/10 = 0 at hy0
    change 4 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 2 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 3 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 1 ∧ q = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 1 at hy2
    change 7 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 13 ∧ r = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 1 at hy3
    change 0 = (D+1)%10 + (D+n)%10 at hv3
    have hstage3 : D = 9 ∧ n = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact Or.inl ⟨rfl,hs⟩
  · change NoOverflow [4,3,7,2] s 0 0 at h
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 4 3 7 2 s h
    change (A+p)/10 = 0 at hy0
    change 4 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 2 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 3 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 1 ∧ q = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 1 at hy2
    change 7 = (C+0)%10 + (C+r)%10 at hv2
    have hstage2 : C = 13 ∧ r = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage2
    change (D+n)/10 = 1 at hy3
    change 2 = (D+1)%10 + (D+n)%10 at hv3
    have hstage3 : D = 10 ∧ n = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage3
    exact Or.inl ⟨rfl,hs⟩
  · change NoOverflow [4,3,9,5] s 0 0 at h
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 4 3 9 5 s h
    change (A+p)/10 = 0 at hy0
    change 4 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 2 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 3 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 1 ∧ q = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 1 at hy2
    change 9 = C%10 + (C+r)%10 at hv2
    have hthird : r = 1 ∧ (C = 9 ∨ C = 14) := by omega
    obtain ⟨rfl,hthird⟩ := hthird
    rcases hthird with rfl | rfl
    · change (D+n)/10 = 1 at hy3
      change 5 = (D+0)%10 + (D+n)%10 at hv3
      have hstage3 : D = 12 ∧ n = 1 := by omega
      obtain ⟨rfl,rfl⟩ := hstage3
      exact Or.inr ⟨rfl,Or.inl hs⟩
    · change (D+n)/10 = 1 at hy3
      change 5 = (D+1)%10 + (D+n)%10 at hv3
      have hstage3 : D = 12 ∧ n = 0 := by omega
      obtain ⟨rfl,rfl⟩ := hstage3
      exact Or.inr ⟨rfl,Or.inr hs⟩
  · change NoOverflow [4,3,9,7] s 0 0 at h
    obtain ⟨A,B,C,D,p,q,r,n,hs,hA,hB,hC,hD,hp,hq,hr,hn,
      hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3⟩ :=
      nongrowing_four_view 4 3 9 7 s h
    change (A+p)/10 = 0 at hy0
    change 4 = (A+0)%10 + (A+p)%10 at hv0
    have hstage0 : A = 2 ∧ p = 0 := by omega
    obtain ⟨rfl,rfl⟩ := hstage0
    change (B+q)/10 = 0 at hy1
    change 3 = (B+0)%10 + (B+q)%10 at hv1
    have hstage1 : B = 1 ∧ q = 1 := by omega
    obtain ⟨rfl,rfl⟩ := hstage1
    change (C+r)/10 = 1 at hy2
    change 9 = C%10 + (C+r)%10 at hv2
    have hthird : r = 1 ∧ (C = 9 ∨ C = 14) := by omega
    obtain ⟨rfl,hthird⟩ := hthird
    rcases hthird with rfl | rfl
    · change (D+n)/10 = 1 at hy3
      change 7 = (D+0)%10 + (D+n)%10 at hv3
      have hstage3 : D = 13 ∧ n = 1 := by omega
      obtain ⟨rfl,rfl⟩ := hstage3
      exact Or.inr ⟨rfl,Or.inl hs⟩
    · change (D+n)/10 = 1 at hy3
      change 7 = (D+1)%10 + (D+n)%10 at hv3
      have hstage3 : D = 13 ∧ n = 0 := by omega
      obtain ⟨rfl,rfl⟩ := hstage3
      exact Or.inr ⟨rfl,Or.inr hs⟩

/-- Reflection preserves the same row while strengthening its width bound. -/
theorem sixteen_growing_source_width
    (K a b z : Nat) (q : Nat → Nat) (hK : 4 ≤ K)
    (hq : Admissible K q)
    (hp : wordPrefix q 4 = [16,4+9*a,8+9*b,1+9*z]) : 7 ≤ K := by
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change q 1 = 4+9*a at h1
  change q 2 = 8+9*b at h2
  change q 3 = 1+9*z at h3
  by_cases hwide : 7 ≤ K
  · exact hwide
  · have hcases : K = 4 ∨ K = 5 ∨ K = 6 := by omega
    rcases hcases with h4 | h5 | h6
    · have hi : K-1-1 = 2 := by omega
      have hs := hq.2.2.2.1 1 (by omega)
      rw [hi,h1,h2] at hs
      omega
    · have hi : K-1-1 = 3 := by omega
      have hs := hq.2.2.2.1 1 (by omega)
      rw [hi,h1,h3] at hs
      omega
    · have hi : K-1-2 = 3 := by omega
      have hs := hq.2.2.2.1 2 (by omega)
      rw [hi,h2,h3] at hs
      omega

private theorem mode_sixteen_four
    (v w x : Nat) (q : Nat → Nat) (K : Nat) (ha : Admissible K q)
    (_hK : 4 ≤ K) (hp : wordPrefix (nextColumns q K) 4 = [16,v,w,x]) :
    DecimalDigits.carry q K = 0 := by
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = 16 at hhead
  exact forward_head_gt_ten_nongrowing q K ha (by omega)

private theorem mode_eight_small_four
    (a v w : Nat) (ha : a < 2) (q : Nat → Nat) (K : Nat)
    (hq : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [8,2+4*a,v,w]) :
    DecimalDigits.carry q K = 0 := by
  have hdead : ∀ s, OverflowTail [2+4*a,v,w] s 17 1 1 → False := by
    intro s h
    obtain ⟨A,p,_tail,_hs,_hA,hp,_hy,hv,_rest⟩ := overflow_uncons h
    simp only [SevenColumn.lowDigit] at hv
    omega
  exact short_forward_nongrowing 8 [2+4*a,v,w] (by decide) (by decide)
    hdead q K hq hK hp

private theorem mode_four_small_four
    (a b z : Nat) (ha : a < 2) (hb : b < 2) (hz : z < 2)
    (q : Nat → Nat) (K : Nat) (hq : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [4,1+2*a,2+2*b+5*a,5*b+2*z]) :
    DecimalDigits.carry q K = 0 := by
  have hdead : ∀ s, OverflowTail [1+2*a,2+2*b+5*a,5*b+2*z] s 13 1 1 → False := by
    intro s h
    obtain ⟨A,p,_s1,_hs0,hA,hp,_hy0,hv0,tail0⟩ := overflow_uncons h
    have hab : a = 0 ∨ a = 1 := by omega
    rcases hab with rfl | rfl
    · simp only [SevenColumn.lowDigit] at hv0
      omega
    · have hfirst : A = 9 ∧ p = 0 := by
        simp only [SevenColumn.lowDigit] at hv0
        omega
      obtain ⟨rfl,rfl⟩ := hfirst
      obtain ⟨B,q,_s2,_hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
      have hsecond : b = 1 ∧ B = 9 ∧ q = 0 := by
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
        omega
      obtain ⟨rfl,rfl,rfl⟩ := hsecond
      obtain ⟨C,r,_s3,_hs2,_hC,hr,hy2,hv2,_tail2⟩ := overflow_uncons tail1
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
      omega
  exact short_forward_nongrowing 4 [1+2*a,2+2*b+5*a,5*b+2*z]
    (by decide) (by decide) hdead q K hq hK hp

private theorem mode_two_zero_four
    (v w : Nat) (q : Nat → Nat) (K : Nat)
    (hq : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [2,0,v,w]) :
    DecimalDigits.carry q K = 0 := by
  have hdead : ∀ s, OverflowTail [0,v,w] s 11 1 1 → False := by
    intro s h
    obtain ⟨A,p,_tail,_hs,_hA,hp,_hy,hv,_rest⟩ := overflow_uncons h
    simp only [SevenColumn.lowDigit] at hv
    omega
  exact short_forward_nongrowing 2 [0,v,w] (by decide) (by decide)
    hdead q K hq hK hp

/-- A head-one actual row cannot have zero followed by a coefficient below nine. -/
theorem actual_one_zero_small_impossible
    (t L v w : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hv : v ≤ 8)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,0,v,w]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have hq : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax := Agent124.PrefixK.nextWidth_le_succ q K
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨_hzero,htail⟩ := growing_four_frame 1 0 v w
    (by decide) (by decide) q K hq hK ho hip
  obtain ⟨A,p,_s1,_hs0,hA,hp,_hy0,hv0,tail0⟩ := overflow_uncons htail
  have hfirst : A = 9 ∧ p = 0 := by
    simp only [SevenColumn.lowDigit] at hv0
    omega
  obtain ⟨rfl,rfl⟩ := hfirst
  obtain ⟨B,r,_s2,_hs1,_hB,hr,hy1,hv1,_tail1⟩ := overflow_uncons tail0
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy1 hv1
  omega

def SameNongrowingStep
    (t L : Nat) (d e : Nat → Nat) (K : Nat) (p s : List Nat) : Prop :=
  Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    wordPrefix (columnSum d L) 4 = p ∧
    wordPrefix (columnSum e K) 4 = s ∧
    NoOverflow p (wordPrefix (columnSum e K) 4) 0 0

def SixteenTwoNongrowingHistory
    (t L a b z : Nat) (d : Nat → Nat) : Prop :=
  7 ≤ L ∧
    ∃ e K, SameNongrowingStep t L d e K
      [16,4+9*a,8+9*b,1+9*z]
      [8,2+4*a,4+4*b+10*a,10*b+(if a=0 then 5*z else 4*z)] ∧
    ∃ f H, SameNongrowingStep (t-1) K e f H
      [8,2+4*a,4+4*b+10*a,10*b+(if a=0 then 5*z else 4*z)]
      [4,1+2*a,2+2*b+5*a,5*b+2*z]

/-- Both displayed ancestors are the actual canonical predecessors with full maps. -/
theorem actual_sixteen_two_nongrowing_history
    (t L a b z : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (ha : a < 2) (hb : b < 2) (hz : z < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,4+9*a,8+9*b,1+9*z]) :
    SixteenTwoNongrowingHistory t L a b z d := by
  have hq : Admissible L (columnSum d L) := canonical_admissible _ _ _ hd
  have hwide := sixteen_growing_source_width L a b z (columnSum d L) hL hq hp
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 16 (4+9*a) (8+9*b) (1+9*z) d
      (by omega) hd hp (mode_sixteen_four (4+9*a) (8+9*b) (1+9*z))
  have heprefix := sixteen_source_nongrowing_shape a b z ha hb hz _ hno
  obtain ⟨f,H,hf,hHK,hw2,hcols2,ho2,hno2⟩ :=
    actual_nongrowing_four_relation (t-1) K 8 (2+4*a) (4+4*b+10*a)
      (10*b+(if a=0 then 5*z else 4*z)) e (by omega) he heprefix
      (mode_eight_small_four a (4+4*b+10*a) (10*b+(if a=0 then 5*z else 4*z)) ha)
  have hfprefix := eight_source_nongrowing_shape a b z ha hb hz _ hno2
  exact ⟨hwide,e,K,⟨he,hKL,hw,hcols,ho,hp,heprefix,hno⟩,
    f,H,⟨hf,hHK,hw2,hcols2,ho2,heprefix,hfprefix,hno2⟩⟩

/-- The first-bit-zero arm reaches the accepted head-one obstruction on the same row. -/
theorem actual_four_one_impossible
    (t L b z : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hb : b < 2) (hz : z < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,1,2+2*b,5*b+2*z]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 4 1 (2+2*b) (5*b+2*z) d hL hd hp
      (by simpa using mode_four_small_four 0 b z (by decide) hb hz)
  rcases four_one_nongrowing_cases b z hb hz _ hno with hfirst | hsecond
  · obtain ⟨_hb,_hz,hprefix⟩ := hfirst
    obtain ⟨f,H,hf,hHK,_hw2,_hcols2,_ho2,hno2⟩ :=
      actual_nongrowing_four_relation (t-1) K 2 0 11 0 e (by omega) he hprefix
        (mode_two_zero_four 11 0)
    have hsource := two_zero_eleven_nongrowing_shape _ hno2
    exact actual_one_zero_small_impossible ((t-1)-1) H 5 10 f
      (by omega) (by decide) hf hsource
  · obtain ⟨_hb,hprefix⟩ := hsecond
    obtain ⟨f,H,hf,hHK,_hw2,_hcols2,_ho2,hno2⟩ :=
      actual_nongrowing_four_relation (t-1) K 2 0 12 (2+z) e (by omega) he hprefix
        (mode_two_zero_four 12 (2+z))
    have hsource := two_zero_twelve_nongrowing_shape z hz _ hno2
    exact actual_one_zero_small_impossible ((t-1)-1) H 6 1 f
      (by omega) (by decide) hf hsource

theorem actual_sixteen_first_bit_one
    (t L a b z : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (ha : a < 2) (hb : b < 2) (hz : z < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,4+9*a,8+9*b,1+9*z]) : a = 1 := by
  obtain ⟨hwide,e,K,step1,f,H,step2⟩ :=
    actual_sixteen_two_nongrowing_history t L a b z d hL ha hb hz hd hp
  have ha01 : a = 0 ∨ a = 1 := by omega
  rcases ha01 with rfl | ha1
  · have hsource : wordPrefix (columnSum f H) 4 = [4,1,2+2*b,5*b+2*z] := by
      simpa using step2.2.2.2.2.2.2.1
    exact False.elim (actual_four_one_impossible ((t-1)-1) H b z f
      (by have hK := step1.2.1; have hH := step2.2.1; omega) hb hz step2.1 hsource)
  · exact ha1

def SixteenContinuedHistory
    (t L a b z : Nat) (d : Nat → Nat) : Prop :=
  a = 1 ∧ 7 ≤ L ∧
    ∃ e K, SameNongrowingStep t L d e K
      [16,4+9*a,8+9*b,1+9*z] [8,6,14+4*b,10*b+4*z] ∧
    ∃ f H, SameNongrowingStep (t-1) K e f H
      [8,6,14+4*b,10*b+4*z] [4,3,7+2*b,5*b+2*z] ∧
    ∃ g J, Canonical (orbit 196 (((t-1)-1)-1)) g J ∧ J = H ∧
      nextWidth (columnSum g J) J = H ∧
      (∀ i, i < H → nextColumns (columnSum g J) J i = columnSum f H i) ∧
      DecimalDigits.carry (columnSum g J) J = 0 ∧
      NoOverflow [4,3,7+2*b,5*b+2*z] (wordPrefix (columnSum g J) 4) 0 0 ∧
      ((b = 0 ∧ wordPrefix (columnSum g J) 4 = [2,1,13,9+z]) ∨
       (b = 1 ∧ (wordPrefix (columnSum g J) 4 = [2,1,9,12+z] ∨
                 wordPrefix (columnSum g J) 4 = [2,1,14,12+z])))

/-- Three genuine nongrowing steps, including both possible terminal boundary rows. -/
theorem actual_sixteen_continued_history
    (t L a b z : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (ha : a < 2) (hb : b < 2) (hz : z < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [16,4+9*a,8+9*b,1+9*z]) :
    SixteenContinuedHistory t L a b z d := by
  have ha1 := actual_sixteen_first_bit_one t L a b z d hL ha hb hz hd hp
  obtain ⟨hwide,e,K,step1,f,H,step2⟩ :=
    actual_sixteen_two_nongrowing_history t L a b z d hL ha hb hz hd hp
  have hK := step1.2.1
  have hH := step2.2.1
  have hX : 4+4*b+10 = 14+4*b := by omega
  have hY : 2+2*b+5 = 7+2*b := by omega
  have hfirst : SameNongrowingStep t L d e K
      [16,4+9*a,8+9*b,1+9*z] [8,6,14+4*b,10*b+4*z] := by
    simpa [ha1,hX] using step1
  have hsecond : SameNongrowingStep (t-1) K e f H
      [8,6,14+4*b,10*b+4*z] [4,3,7+2*b,5*b+2*z] := by
    simpa [ha1,hX,hY] using step2
  have hsource := hsecond.2.2.2.2.2.2.1
  obtain ⟨g,J,hg,hJH,hw3,hcols3,ho3,hno3⟩ :=
    actual_nongrowing_four_relation ((t-1)-1) H 4 3 (7+2*b) (5*b+2*z) f
      (by omega) hsecond.1 hsource
      (by simpa [hY] using mode_four_small_four 1 b z (by decide) hb hz)
  have hcases := four_three_nongrowing_cases b z hb hz _ hno3
  exact ⟨ha1,hwide,e,K,hfirst,f,H,hsecond,g,J,hg,hJH,hw3,hcols3,ho3,hno3,hcases⟩

def FifteenThreeSixZeroContinuedAncestry (t L : Nat) (d : Nat → Nat) : Prop :=
  wordPrefix (columnSum d L) 4 = [15,3,6,0] ∧ 7 ≤ L ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [15,3,6,0] (wordPrefix (columnSum e K) 4) 0 0 ∧
      wordPrefix (columnSum e K) 4 = [7,11,12,9] ∧
      ∃ f H, Canonical (orbit 196 ((t-1)-1)) f H ∧ H+1 = K ∧
        nextWidth (columnSum f H) H = K ∧
        (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
        ∃ a b z n, SevenElevenTwelveGrowingPorts (columnSum f H) H a b z n ∧
          SixteenContinuedHistory ((t-1)-1) H a b z f

/-- Extend the existing witnesses; the original terminal port n remains unchanged. -/
theorem fifteen_three_six_zero_continue_history
    (t L : Nat) (d : Nat → Nat)
    (history : FifteenThreeSixZeroAncestry t L d) :
    FifteenThreeSixZeroContinuedAncestry t L d := by
  obtain ⟨hp,hwide,e,K,he,hKL,hw,hcols,ho,hno,heprefix,
    f,H,hf,hHK,hw2,hcols2,a,b,z,n,hports⟩ := history
  have hkeep := hports
  obtain ⟨ha,hb,hz,_hn,_ho2,_hc1,_hc2,_hc3,_hc4,
    _hr1,_hr2,_hr3,_hr4,hsource⟩ := hports
  have hnew := actual_sixteen_continued_history ((t-1)-1) H a b z f
    (by omega) ha hb hz hf hsource
  exact ⟨hp,hwide,e,K,he,hKL,hw,hcols,ho,hno,heprefix,
    f,H,hf,hHK,hw2,hcols2,a,b,z,n,hkeep,hnew⟩

theorem fifteen_continuation_preserves_ancestry
    (t L : Nat) (d : Nat → Nat)
    (history : FifteenThreeSixZeroContinuedAncestry t L d) :
    FifteenThreeSixZeroAncestry t L d := by
  obtain ⟨hp,hwide,e,K,he,hKL,hw,hcols,ho,hno,heprefix,
    f,H,hf,hHK,hw2,hcols2,a,b,z,n,hports,_hnew⟩ := history
  exact ⟨hp,hwide,e,K,he,hKL,hw,hcols,ho,hno,heprefix,
    f,H,hf,hHK,hw2,hcols2,a,b,z,n,hports⟩

def SixNineNineGrowingContinuedHistory
    (t L r c : Nat) (d : Nat → Nat) : Prop :=
  SixNineNineGrowingCases (columnSum d L) L r c ∧ r = 1 ∧ c = 1 ∧
    ∃ n, SixNineNineGrowingPorts (columnSum d L) L 0 0 0 n 0 ∧
      FifteenThreeSixZeroContinuedAncestry t L d

theorem actual_six_nine_nine_growing_continued_history
    (t L r c : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (history : SixNineNineGrowingCases (columnSum d L) L r c) :
    SixNineNineGrowingContinuedHistory t L r c d := by
  obtain ⟨hkeep,hr,hc,n,hports,hprevious⟩ :=
    actual_six_nine_nine_growing_refined_history t L r c d hL hd history
  exact ⟨hkeep,hr,hc,n,hports,fifteen_three_six_zero_continue_history t L d hprevious⟩

theorem six_nine_nine_continuation_preserves_history
    (t L r c : Nat) (d : Nat → Nat)
    (history : SixNineNineGrowingContinuedHistory t L r c d) :
    SixNineNineGrowingRefinedHistory t L r c d := by
  obtain ⟨hkeep,hr,hc,n,hports,hnew⟩ := history
  exact ⟨hkeep,hr,hc,n,hports,fifteen_continuation_preserves_ancestry t L d hnew⟩

def TwelveEighteenGrowingContinuedAncestry
    (t L r c : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    EighteenBranchNongrowingPorts (columnSum e K) K r c ∧
    ∃ f H, Canonical (orbit 196 ((t-1)-1)) f H ∧
      nextWidth (columnSum f H) H = K ∧
      (∀ i, i < K → nextColumns (columnSum f H) H i = columnSum e K i) ∧
      ((H = K ∧ SixNineNineNongrowingPorts (columnSum f H) H (1+r+4*c) 0 ∧
        ThreeFourNineGrowingHistory ((t-1)-1) H r c f) ∨
       (H+1 = K ∧ SixNineNineGrowingContinuedHistory ((t-1)-1) H r c f))

/-- Preserve the entire nongrowing arm and all earlier r/c choices verbatim. -/
theorem actual_twelve_eighteen_growing_continued_ancestry
    (t L r c : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (hr : r < 2) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [12,18,18,2+2*r+9*c]) :
    TwelveEighteenGrowingContinuedAncestry t L r c d := by
  obtain ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hw2,hcols2,hmodes⟩ :=
    actual_twelve_eighteen_ancestry_history t L r c d hL hr hc hd hp
  refine ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hw2,hcols2,?_⟩
  rcases hmodes with hng | hg
  · exact Or.inl hng
  · exact Or.inr ⟨hg.1,actual_six_nine_nine_growing_continued_history
      ((t-1)-1) H r c f (by omega) hf hg.2⟩

theorem twelve_eighteen_continuation_preserves_ancestry
    (t L r c : Nat) (d : Nat → Nat)
    (history : TwelveEighteenGrowingContinuedAncestry t L r c d) :
    TwelveEighteenGrowingRefinedAncestry t L r c d := by
  obtain ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hw2,hcols2,hmodes⟩ := history
  refine ⟨e,K,he,hKL,hw,hcols,hports,f,H,hf,hw2,hcols2,?_⟩
  rcases hmodes with hng | hg
  · exact Or.inl hng
  · exact Or.inr ⟨hg.1,six_nine_nine_continuation_preserves_history
      ((t-1)-1) H r c f hg.2⟩


#print axioms sixteen_source_nongrowing_shape
#print axioms eight_source_nongrowing_shape
#print axioms four_one_nongrowing_cases
#print axioms two_zero_eleven_nongrowing_shape
#print axioms two_zero_twelve_nongrowing_shape
#print axioms four_three_nongrowing_cases
#print axioms sixteen_growing_source_width
#print axioms actual_one_zero_small_impossible
#print axioms actual_sixteen_two_nongrowing_history
#print axioms actual_four_one_impossible
#print axioms actual_sixteen_first_bit_one
#print axioms actual_sixteen_continued_history
#print axioms fifteen_three_six_zero_continue_history
#print axioms fifteen_continuation_preserves_ancestry
#print axioms actual_six_nine_nine_growing_continued_history
#print axioms six_nine_nine_continuation_preserves_history
#print axioms actual_twelve_eighteen_growing_continued_ancestry
#print axioms twelve_eighteen_continuation_preserves_ancestry

end Actual196FourteenSourceEighteenOneGrowingContinuation
