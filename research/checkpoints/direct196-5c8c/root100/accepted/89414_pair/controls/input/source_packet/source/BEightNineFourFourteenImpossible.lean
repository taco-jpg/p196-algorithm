import P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenEighteenNineObstruction

/-!
SOURCE_ONLY_UNCOMPILED. Actual89414 is excluded through the SAME two
nongrowing canonical predecessors44126 and2263. The existing CP162 growing
bounds and actual2263 exclusion are applied directly. Both original
three-gate supplier qualifications remain unchanged. All scalar inversions
use the accepted public uniqueness and zero-port-nine APIs. No accepted
utility proof is copied, no provider is replayed, and no transition query
is used. This statement does not remove the growing894fourth9 branch.
-/
namespace Direct196Overflow.BEightNineFourFourteenImpossible

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
  (nongrowing_inverse_unique nine_zero_ports)
open Actual196FourteenSourceEighteenZeroReturn
  (nongrowing_uncons short_forward_nongrowing actual_nongrowing_four_relation)
open Actual196TwoFourteenOuterOneZero
  (five_family_eight_nine_four_growing_upper
   five_family_four_four_twelve_growing_impossible
   actual_five_family_two_two_six_three_impossible)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem eight_nine_four_fourteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [8,9,4,14] s 0 0) :
    s = [4,4,12,6] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 8 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0=4 := by simpa using heq0
  have hp0 : z0=0 := by simpa using hport0
  rw [hlow0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hp1,hlow1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 4 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2=12 := by simpa using heq2
  have hp2 : z2=0 := by simpa using hport2
  rw [hlow2,hp2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 14 a3 1 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3=6 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

private theorem four_four_twelve_six_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,4,12,6] s 0 0) :
    s = [2,2,6,3] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0=2 := by simpa using heq0
  have hp0 : z0=0 := by simpa using hport0
  rw [hlow0,hp0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 4 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1=2 := by simpa using heq1
  have hp1 : z1=0 := by simpa using hport1
  rw [hlow1,hp1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 12 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2=6 := by simpa using heq2
  have hp2 : z2=0 := by simpa using hport2
  rw [hlow2,hp2] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 6 a3 0 0 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3=3 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

/-- The two actual nongrowing steps keep their own widths and complete
column maps. The final2263 obstruction is the existing CP162 theorem. -/
theorem actual_eight_nine_four_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5≤L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4=[8,9,4,14]) : False := by
  have dead894 : ∀ s,OverflowTail [9,4,14] s 17 1 1 → False := by
    intro s h
    have bound := five_family_eight_nine_four_growing_upper 14 s h
    omega
  have mode894 : ∀ q K,Admissible K q → 4≤K →
      wordPrefix (nextColumns q K) 4=[8,9,4,14] →
      DecimalDigits.carry q K=0 := by
    intro q K ha hK image
    exact short_forward_nongrowing 8 [9,4,14] (by decide) (by decide)
      dead894 q K ha (by change 4≤K; exact hK) image
  obtain ⟨e,K,canE,widthE,_nextE,_mapE,_zeroE,noE⟩ :=
    actual_nongrowing_four_relation t L 8 9 4 14 d hL hd hp mode894
  have headE : wordPrefix (columnSum e K) 4=[4,4,12,6] :=
    eight_nine_four_fourteen_nongrowing_source _ noE
  have mode4412 : ∀ q R,Admissible R q → 4≤R →
      wordPrefix (nextColumns q R) 4=[4,4,12,6] →
      DecimalDigits.carry q R=0 := by
    intro q R ha hR image
    exact short_forward_nongrowing 4 [4,12,6] (by decide) (by decide)
      (five_family_four_four_twelve_growing_impossible 6)
      q R ha (by change 4≤R; exact hR) image
  obtain ⟨f,R,canF,widthF,_nextF,_mapF,_zeroF,noF⟩ :=
    actual_nongrowing_four_relation (t-1) K 4 4 12 6 e
      (by omega) canE headE mode4412
  have headF : wordPrefix (columnSum f R) 4=[2,2,6,3] :=
    four_four_twelve_six_nongrowing_source _ noF
  exact actual_five_family_two_two_six_three_impossible
    (t-1-1) R f (by omega) canF headF

#print axioms Direct196Overflow.BEightNineFourFourteenImpossible.actual_eight_nine_four_fourteen_impossible

end Direct196Overflow.BEightNineFourFourteenImpossible
