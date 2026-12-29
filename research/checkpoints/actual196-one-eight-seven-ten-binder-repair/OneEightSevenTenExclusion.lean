import P196.Actual196FourteenSourceNineReturnSlice07

/-! SOURCE_ONLY_UNCOMPILED. Actual18710 uses the existing
ten-seven-zero-family exclusion on its SAME growing predecessor. -/
namespace P196.Actual196NongrowthAdjacency.OneEightSevenTenExclusion
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196FourteenSourceNineReturnSlice
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem growing_scalar
    (A B C p q r : Nat) (_hA : A<19) (hB : B<19) (hC : C<19)
    (hp : p<2) (hq : q<2) (hr : r<2)
    (port1 : (A+q)/10=p) (port2 : (B+r)/10=q)
    (first : 8=(A+1)%10+(10+p)%10)
    (second : 7=(B+(A+1)/10)%10+(A+q)%10)
    (third : 10=(C+(B+(A+1)/10)/10)%10+(B+r)%10) :
    A=7+9*p ∧ B=0 ∧ C=9 := by
  have pc : p=0 ∨ p=1 := by omega
  have qc : q=0 ∨ q=1 := by omega
  have rc : r=0 ∨ r=1 := by omega
  rcases pc with rfl | rfl <;> rcases qc with rfl | rfl <;>
    rcases rc with rfl | rfl <;> refine ⟨?_,?_,?_⟩ <;> omega

private theorem growing_source
    (s : List Nat) (h : OverflowTail [8,7,10] s 10 1 1) :
    ∃ p, p<2 ∧ s.getD 0 0=7+9*p ∧ s.getD 1 0=0 ∧ s.getD 2 0=9 := by
  obtain ⟨A,p,_s1,hs0,hA,hp,_hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,_tail2⟩ := overflow_uncons tail1
  have port1 : (A+q)/10=p := by simpa only [SevenColumn.carry] using hy1
  have port2 : (B+r)/10=q := by simpa only [SevenColumn.carry] using hy2
  have first : 8=(A+1)%10+(10+p)%10 := by
    simpa only [SevenColumn.lowDigit] using hv0
  have second : 7=(B+(A+1)/10)%10+(A+q)%10 := by
    simpa only [SevenColumn.lowDigit,SevenColumn.carry] using hv1
  have third : 10=(C+(B+(A+1)/10)/10)%10+(B+r)%10 := by
    simpa only [SevenColumn.lowDigit,SevenColumn.carry] using hv2
  have values := growing_scalar A B C p q r hA hB hC hp hq hr
    port1 port2 first second third
  refine ⟨p,hp,?_⟩
  rw [hs0,hs1,hs2]
  exact values

theorem actual196_one_eight_seven_ten_impossible
    (k W : Nat) (d : Nat → Nat) (hW : 5≤W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4=[1,8,7,10]) : False := by
  have positive := actual_width_four_positive k W d (by omega) hcanon
  have head := congrArg (fun s : List Nat => s.getD 0 0) hprefix
  change columnSum d W 0=1 at head
  obtain ⟨e,K,can,width,join,one⟩ :=
    actual_head_one_growing_predecessor k W d positive (by omega) hcanon head
  have ad : Admissible K (columnSum e K) := canonical_admissible _ _ _ can
  have next : nextWidth (columnSum e K) K=W := width
  have growth : DecimalDigits.carry (columnSum e K) K=1 := one
  have same : K+1=W := by simpa [nextWidth,growth] using next
  have room : 4≤K := by omega
  have image := (image_four (columnSum e K) K W d (by omega) join).trans hprefix
  obtain ⟨headRaw,tailRaw⟩ := growing_four_frame 1 8 7 10
    (by decide) (by decide) (columnSum e K) K ad room growth image
  have h0 : columnSum e K 0=10 := by simpa only [Nat.reduceAdd] using headRaw
  have tail : OverflowTail [8,7,10] (segment (columnSum e K) 1 3) 10 1 1 := by
    simpa only [Nat.reduceAdd] using tailRaw
  obtain ⟨p,hp,h1,h2,h3⟩ := growing_source (segment (columnSum e K) 1 3) tail
  change columnSum e K 1=7+9*p at h1
  change columnSum e K 2=0 at h2
  change columnSum e K 3=9 at h3
  have source : wordPrefix (columnSum e K) 4=[10,7+9*p,0,9] := by
    rw [prefix_four,h0,h1,h2,h3]
  have five : 5≤K := by
    by_cases large : 5≤K
    · exact large
    · exfalso
      have K4 : K=4 := by omega
      have sym := ad.2.2.2.1 1 (by omega)
      have eq : columnSum e K 1=columnSum e K 2 := by
        simpa only [K4,Nat.reduceSub] using sym
      omega
  exact actual_ten_seven_zero_family_impossible (k-1) K p 0 0 e five
    hp (by decide) (by decide) (by omega) (by decide) can
    (by simpa only [Nat.mul_zero,Nat.add_zero] using source)

end P196.Actual196NongrowthAdjacency.OneEightSevenTenExclusion

#print axioms P196.Actual196NongrowthAdjacency.OneEightSevenTenExclusion.actual196_one_eight_seven_ten_impossible
