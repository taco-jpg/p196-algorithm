import P196.Actual196FourteenSourceNineReturnSlice08

/-!
SOURCE_ONLY_UNCOMPILED. Actual-orbit upper-fourth obstruction used by the
zero-third [10,18,0,18] continuation. Existing CP151 middle and large-prefix
exclusions are reused. No arbitrary-word exclusion or all-time conclusion
is asserted. All prefixes below are coefficient prefixes.
-/
namespace P196.Actual196NongrowthAdjacency.FiveThirteenFifteenUpperExclusion

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196FourteenSourceNineReturnSlice

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 400000

private theorem large_output_low_one_high_zero
    (v a z : Nat) (hv : 10 ≤ v) (ha : a < 19) (hz : z < 2)
    (high : SevenColumn.carry a z = 0)
    (emitted : v = SevenColumn.lowDigit a 1 + SevenColumn.lowDigit a z) :
    4 ≤ a ∧ a ≤ 8 := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at high emitted
  constructor <;> omega

private theorem positive_output_both_one
    (v a z : Nat) (hv : 1 ≤ v) (ha : a < 19) (hz : z < 2)
    (high : SevenColumn.carry a z = 1)
    (emitted : v = SevenColumn.lowDigit a 1 + SevenColumn.lowDigit a z) :
    10 ≤ a := by
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at high emitted
  omega

private theorem two_sixteen_seventeen_middle_source
    (v : Nat) (hv4 : 4 ≤ v) (hv8 : v ≤ 8) (s : List Nat)
    (h : SevenColumn.NoOverflow [2,16,17,v] s 0 0) :
    ∃ a, 12 ≤ a ∧ s = [1,8,8,a] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0=1 := by simpa using heq0
  have hz0' : z0=0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 16 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1=8 := by simpa using heq1
  have hz1' : z1=0 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 17 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2=8 := by simpa using heq2
  have hz2' : z2=1 := by simpa using hport2
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique v a3 0 1 z3
    (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have large : 12 ≤ a3 := by omega
  cases tail3
  refine ⟨a3,large,?_⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2]

private theorem actual_two_sixteen_seventeen_middle_impossible
    (k W v : Nat) (d : Nat → Nat) (hW : 5 ≤ W)
    (hv4 : 4 ≤ v) (hv8 : v ≤ 8)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4 = [2,16,17,v]) : False := by
  have hk := actual_width_four_positive k W d (by omega) hcanon
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns k W d hk hcanon
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = W at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K W d (by omega) hcols).trans hprefix
  have hdead : ∀ s, OverflowTail [16,17,v] s 11 1 1 → False := by
    intro s htail
    obtain ⟨a,z,_s,_heq,_ha,hz,hy,hv,_tail⟩ := overflow_uncons htail
    have hbound := growing_output_bounds 2 1 16 a z (by decide) hz hy hv
    omega
  have ho := short_forward_nongrowing 2 [16,17,v]
    (by decide) (by decide) hdead q K hadm (by change 4 ≤ K; exact hK) hip
  have hKW : K=W := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [2,16,17,v] hadm hK ho hip
  obtain ⟨a,ha,hsource⟩ := two_sixteen_seventeen_middle_source v hv4 hv8 _ hno
  exact actual_one_eight_eight_large_impossible (k-1) K a e
    (by omega) ha he hsource

private theorem five_thirteen_fifteen_growing_prefix
    (q : Nat → Nat) (K v : Nat) (hadm : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [5,13,15,v]) :
    ∃ p z, p < 2 ∧ z < 2 ∧ wordPrefix q 3 = [14,8+9*p,7+9*z] := by
  obtain ⟨h0,_tail⟩ := growing_four_frame 5 13 15 v
    (by decide) (by decide) q K hadm hK ho hp
  change q 0=14 at h0
  have hc1 : DecimalDigits.carry q 1=1 := by
    change (q 0+0)/10=1
    rw [h0]
  let p := DecimalDigits.carry q (K-1)
  let z := DecimalDigits.carry q (K-2)
  have hpbit : p < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-1) (Nat.sub_le K 1)
    dsimp [p]
    omega
  have hzbit : z < 2 := by
    have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-2) (Nat.sub_le K 2)
    dsimp [z]
    omega
  have he1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have he2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  change nextColumns q K 1=13 at he1
  change nextColumns q K 2=15 at he2
  have upper1 : DecimalDigits.carry q (K-1+1)=1 := by
    rw [show K-1+1=K by omega]
    exact ho
  obtain ⟨h1,hc2⟩ := growing_actual_interior_balance q K 1 5 8 1 hadm
    (by decide) (by omega) ho (by decide) (by decide) (by decide)
    (by simpa using h0) hc1 upper1 he1
  change q 1=8+9*p at h1
  change DecimalDigits.carry q 2=p at hc2
  have upper2 : DecimalDigits.carry q (K-2+1)=p := by
    rw [show K-2+1=K-1 by omega]
  obtain ⟨h2,_hc3⟩ := growing_actual_interior_balance q K 2 8 7 p hadm
    (by decide) (by omega) ho (by decide) (by decide) hpbit
    h1 hc2 upper2 he2
  change q 2=7+9*z at h2
  refine ⟨p,z,hpbit,hzbit,?_⟩
  rw [prefix_three,h0,h1,h2]

private theorem five_thirteen_fifteen_large_source
    (v : Nat) (hv : 10 ≤ v) (s : List Nat)
    (h : SevenColumn.NoOverflow [5,13,15,v] s 0 0) :
    ∃ a, 4 ≤ a ∧ a ≤ 8 ∧ s = [2,16,17,a] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0=2 := by simpa using heq0
  have hz0' : z0=1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 13 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1=16 := by simpa using heq1
  have hz1' : z1=1 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 15 a2 1 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2=17 := by simpa using heq2
  have hz2' : z2=0 := by simpa using hport2
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨lower,upper⟩ := large_output_low_one_high_zero v a3 z3 hv ha3 hz3 hy3 hv3
  cases tail3
  refine ⟨a3,lower,upper,?_⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2]

theorem actual196_five_thirteen_fifteen_upper_impossible
    (k W v : Nat) (d : Nat → Nat) (hW : 6 ≤ W) (hv : 10 ≤ v)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 4 = [5,13,15,v]) : False := by
  have hk := actual_width_four_positive k W d (by omega) hcanon
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns k W d hk hcanon
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = W at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 5 ≤ K := by omega
  have hip := (image_four q K W d (by omega) hcols).trans hprefix
  have ho : DecimalDigits.carry q K=0 := by
    by_cases flat : DecimalDigits.carry q K=0
    · exact flat
    · have hb := DecimalDigits.carry_bounded q K hadm.2.2.1 K (Nat.le_refl K)
      have grow : DecimalDigits.carry q K=1 := by omega
      obtain ⟨p,z,hpbit,hzbit,hsource⟩ :=
        five_thirteen_fifteen_growing_prefix q K v hadm (by omega) grow hip
      exact False.elim (actual_fourteen_eight_middle_impossible
        (k-1) K 7 p z e hK (by decide) (by decide) hpbit hzbit he hsource)
  have hno := nongrowing_prefix q K 4 [5,13,15,v] hadm (by omega) ho hip
  obtain ⟨a,lower,upper,hsource⟩ := five_thirteen_fifteen_large_source v hv _ hno
  exact actual_two_sixteen_seventeen_middle_impossible
    (k-1) K a e hK lower upper he hsource

private theorem eleven_seven_twelve_positive_source
    (v : Nat) (hv : 1 ≤ v) (s : List Nat)
    (h : SevenColumn.NoOverflow [11,7,12,v] s 0 0) :
    ∃ a, 10 ≤ a ∧ s = [5,13,15,a] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 11 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0=5 := by simpa using heq0
  have hz0' : z0=1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 7 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1=13 := by simpa using heq1
  have hz1' : z1=1 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 12 a2 1 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2=15 := by simpa using heq2
  have hz2' : z2=1 := by simpa using hport2
  rw [hlow2,hz2'] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have lower := positive_output_both_one v a3 z3 hv ha3 hz3 hy3 hv3
  cases tail3
  refine ⟨a3,lower,?_⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2]

theorem actual196_eleven_seven_twelve_fourth_zero
    (k W : Nat) (d : Nat → Nat) (hW : 6 ≤ W)
    (hcanon : Canonical (orbit 196 k) d W)
    (hprefix : wordPrefix (columnSum d W) 3 = [11,7,12]) :
    columnSum d W 3=0 := by
  by_cases zero : columnSum d W 3=0
  · exact zero
  · have positive : 1 ≤ columnSum d W 3 := by omega
    have p0 := congrArg (fun xs : List Nat => xs.getD 0 0) hprefix
    have p1 := congrArg (fun xs : List Nat => xs.getD 1 0) hprefix
    have p2 := congrArg (fun xs : List Nat => xs.getD 2 0) hprefix
    change columnSum d W 0=11 at p0
    change columnSum d W 1=7 at p1
    change columnSum d W 2=12 at p2
    have prefix4 : wordPrefix (columnSum d W) 4=[11,7,12,columnSum d W 3] := by
      rw [prefix_four,p0,p1,p2]
    have hk := actual_width_four_positive k W d (by omega) hcanon
    obtain ⟨e,K,he,hwidth,hcols⟩ :=
      ZeroGapASecondActual.previous_columns k W d hk hcanon
    let q := columnSum e K
    have hadm : Admissible K q := canonical_admissible _ _ _ he
    change nextWidth q K = W at hwidth
    have hip := (image_four q K W d (by omega) hcols).trans prefix4
    have emitted0 : nextColumns q K 0=11 := (hcols 0 (by omega)).trans p0
    have ho := forward_head_gt_ten_nongrowing q K hadm (by omega)
    have hKW : K=W := by simpa [nextWidth,ho] using hwidth
    have hno := nongrowing_prefix q K 4 [11,7,12,columnSum d W 3]
      hadm (by omega) ho hip
    obtain ⟨a,ha,hsource⟩ := eleven_seven_twelve_positive_source
      (columnSum d W 3) positive _ hno
    exact False.elim (actual196_five_thirteen_fifteen_upper_impossible
      (k-1) K a e (by omega) ha he hsource)

end P196.Actual196NongrowthAdjacency.FiveThirteenFifteenUpperExclusion

#print axioms P196.Actual196NongrowthAdjacency.FiveThirteenFifteenUpperExclusion.actual196_five_thirteen_fifteen_upper_impossible
#print axioms P196.Actual196NongrowthAdjacency.FiveThirteenFifteenUpperExclusion.actual196_eleven_seven_twelve_fourth_zero
