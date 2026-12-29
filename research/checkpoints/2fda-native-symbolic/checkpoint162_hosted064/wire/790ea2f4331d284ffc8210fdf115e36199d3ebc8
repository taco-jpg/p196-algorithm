import P196.Actual196FourteenEFamilyRestriction

/-!
The accepted E-family obstruction excludes actual [3,11,18,V] with V at least10.
The SAME nongrowing fourth frames extend that endpoint to actual [7,3,18,V]
with V at least9, then to arbitrary actual [14,7,17]. The fourth coefficient
is read from the supplied canonical row; no new age premise is introduced.
The old fourth-specific 9*r family receives no duplicate mathematical credit.
Source-only preparation. Native compilation and independent peer remain pending.
-/
namespace Actual196FourteenSevenSeventeenObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The first three inverse frames are reused from accepted source83d07316;
only the fourth conclusion is extended from the old bit family to its bound. -/
private theorem fourteen_seven_seventeen_nongrowing_lower
    (v : Nat) (s : List Nat) (h : NoOverflow [14,7,17,v] s 0 0) :
    ∃ V, s = [7,3,18,V] ∧ 9 ≤ V := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ :=
    nongrowing_inverse_unique (14) a0 (0) (0) z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 7 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique (7) a1 (0) (0) z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 3 := by simpa using heq1
  have hz1eq : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ :=
    nongrowing_inverse_unique (17) a2 (0) (1) z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 18 := by simpa using heq2
  have hz2eq : z2 = 1 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,_ha3,hz3,hy3,_hv3,tail3⟩ :=
    nongrowing_uncons tail2
  have hlarge : 9 ≤ a3 := by
    have hreverse := hy3
    simp only [SevenColumn.carry] at hreverse
    omega
  cases tail3
  refine ⟨a3,?_,hlarge⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2]

/-- The SAME actual fourth coefficient supplies the high-fourth guard of
the accepted [3,11,18] obstruction. -/
private theorem seven_three_eighteen_nongrowing_lower
    (v : Nat) (hvlarge : 9 ≤ v)
    (s : List Nat) (h : NoOverflow [7,3,18,v] s 0 0) :
    ∃ V, s = [3,11,18,V] ∧ 14 ≤ V := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ :=
    nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ :=
    nongrowing_inverse_unique (7) a0 (0) (0) z0
      (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 3 := by simpa using heq0
  have hz0eq : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ :=
    nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ :=
    nongrowing_inverse_unique (3) a1 (0) (1) z1
      (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 11 := by simpa using heq1
  have hz1eq : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ :=
    nongrowing_uncons tail1
  have h2 : a2 = 18 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  have hz2eq : z2 = 1 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  have hlow2 : SevenColumn.carry a2 1 = 1 := by
    simp [h2,SevenColumn.carry]
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ :=
    nongrowing_uncons tail2
  have hlarge : 14 ≤ a3 := by
    have hreverse := hy3
    have hvalue := hv3
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hreverse hvalue
    omega
  cases tail3
  refine ⟨a3,?_,hlarge⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2]

/-- Exact private declaration reused from accepted EFamilyRestriction83d07316;
zero new helper credit. -/
private theorem seven_three_eighteen_growing_impossible
    (v : Nat) (s : List Nat)
    (h : OverflowTail [3,18,v] s 16 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
  simp only [SevenColumn.lowDigit] at hv
  omega

theorem actual_seven_three_eighteen_large_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hv : 9 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [7,3,18,v]) : False := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [7,3,18,v] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hprefix
    exact short_forward_nongrowing 7 [3,18,v] (by decide) (by decide)
      (seven_three_eighteen_growing_impossible v) q K ha
      (by change 4 ≤ K; exact hK) hprefix
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 7 3 18 v d hL hd hp hmode
  obtain ⟨V,hs,hV⟩ := seven_three_eighteen_nongrowing_lower v hv _ hno
  exact Actual196FourteenEFamilyRestriction.actual_three_eleven_eighteen_high_impossible
    (t-1) K V e (by omega) (by omega) he hs

theorem actual_fourteen_seven_seventeen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [14,7,17]) : False := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  change columnSum d L 0 = 14 at h0
  change columnSum d L 1 = 7 at h1
  change columnSum d L 2 = 17 at h2
  have hp4 : wordPrefix (columnSum d L) 4 = [14,7,17,columnSum d L 3] := by
    rw [prefix_four,h0,h1,h2]
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 14 7 17 (columnSum d L 3)
      d hL hd hp4 (by
        intro q K ha _hK hip
        have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
        change nextColumns q K 0 = 14 at hhead
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  obtain ⟨V,hs,hV⟩ := fourteen_seven_seventeen_nongrowing_lower _ _ hno
  exact actual_seven_three_eighteen_large_impossible
    (t-1) K V e (by omega) hV he hs

/-- A restriction on the ORIGINAL u and v of the supplied SAME canonical R.
No fourth or fifth value, predecessor witness, or other bit is identified. -/
theorem actual_final_f_zero_q_r_second_third_bits
    (t L u v : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hu : u < 2) (hv : v < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [14,7+9*u,8+9*v]) :
    u = 1 ∨ v = 0 := by
  by_cases hu1 : u = 1
  · exact Or.inl hu1
  · have hu0 : u = 0 := by omega
    by_cases hv0 : v = 0
    · exact Or.inr hv0
    · have hv1 : v = 1 := by omega
      have hfixed : wordPrefix (columnSum d L) 3 = [14,7,17] := by
        simpa [hu0,hv1] using hp
      exact False.elim
        (actual_fourteen_seven_seventeen_impossible t L d hL hd hfixed)

end Actual196FourteenSevenSeventeenObstruction

#print axioms Actual196FourteenSevenSeventeenObstruction.actual_seven_three_eighteen_large_impossible
#print axioms Actual196FourteenSevenSeventeenObstruction.actual_fourteen_seven_seventeen_impossible
#print axioms Actual196FourteenSevenSeventeenObstruction.actual_final_f_zero_q_r_second_third_bits
