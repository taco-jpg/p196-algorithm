import P196.Actual196TwoFourteenOuterFirstRows

/-!
The original source-nine versus source-fourteen split is retained while
recovering the SAME [10,15,9,8] predecessor.  These existing proofs are
attributed to R24 source 970b286d.  The local nine-boundary adapter applies
the already native-verified EighteenModes theorem; it makes no new
uniqueness assumption at output nine.
-/
namespace Actual196TwoFourteenOuterAncestry

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneLowReturnObstruction
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196FourteenSourceNineReturnSlice
  (growing_actual_interior_balance first_three_of_four FiveTwelveGrowingPorts)
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nine_zero_one_cases
    (a z : Nat) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 9 = lowDigit a 0 + lowDigit a z) :
    z = 1 ∧ (a = 9 ∨ a = 14) := by
  obtain ⟨b,hb,heq,hz1,_hcarry⟩ :=
    Actual196FourteenSourceEighteenModes.nine_upper_one_boundary a z ha hz hy hv
  refine ⟨hz1,?_⟩
  have hb01 : b = 0 ∨ b = 1 := by omega
  rcases hb01 with hb0 | hb1
  · exact Or.inl (by omega)
  · exact Or.inr (by omega)

private theorem prefix_five (q : Nat → Nat) :
    wordPrefix q 5 = [q 0,q 1,q 2,q 3,q 4] := by
  rw [wordPrefix_eq_range_map]
  rfl

private theorem five_forward_nongrowing
    (v a b c d start x : Nat)
    (hfirst : overflowFirst v = start) (hport : SevenColumn.carry start 0 = x)
    (hdead : ∀ s, OverflowTail [a,b,c,d] s start x 1 → False)
    (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 5 ≤ K)
    (hp : wordPrefix (nextColumns q K) 5 = [v,a,b,c,d]) :
    DecimalDigits.carry q K = 0 := by
  by_cases ho : DecimalDigits.carry q K = 0
  · exact ho
  · have hc := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have ho1 : DecimalDigits.carry q K = 1 := by omega
    have htail := actual_overflowTail q K 1 4 ha (by decide) (by omega) ho1
    have hidx : K-1+1 = K := by omega
    rw [Nat.sub_self,hidx,ho1] at htail
    change OverflowTail (segment (nextColumns q K) 1 4) (segment q 1 4)
      (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
    have hhead := congrArg (fun w : List Nat => w.headD 0) hp
    change nextColumns q K 0 = v at hhead
    have hemit := folded_emission_overflow q K 0 ha.1 ho1
    have houter : v = 1 + SevenColumn.lowDigit (q 0) 0 := by
      rw [← hhead]
      simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho1,
        DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
    have hq0 : q 0 < 19 := by
      have hh := ha.2.2.1 0 ha.1
      omega
    obtain ⟨z,hz,hy⟩ := htail.outer_carry
    obtain ⟨_hv,heq⟩ := overflowFirst_eq hq0 hz hy houter
    have hzero : q 0 = start := by
      rw [hfirst] at heq
      exact heq.symm
    have hrest := congrArg List.tail hp
    change segment (nextColumns q K) 1 4 = [a,b,c,d] at hrest
    rw [hrest,hzero,hport] at htail
    exact False.elim (hdead _ htail)

theorem one_six_large_growing_impossible
    (v : Nat) (hvlarge : 16 ≤ v) (s : List Nat)
    (h : OverflowTail [6,v] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  obtain ⟨hsource,hlow⟩ := growing_source_balance 1 5 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow,hsource] at hv2
  rw [hsource] at hy2
  have hbound := growing_output_bounds 5 z v b w hz hw hy2 hv2
  omega

theorem actual_one_six_large_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 4 ≤ L) (hvlarge : 16 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,6,v]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hz := short_forward_nongrowing 1 [6,v] (by decide) (by decide)
    (one_six_large_growing_impossible v hvlarge) q K hadm
    (by change 3 ≤ K; omega) hip
  omega

theorem two_thirteen_even_large_nongrowing_source
    (a : Nat) (ha : a < 2) (s : List Nat)
    (h : NoOverflow [2,13,14+2*a] s 0 0) :
    s = [1,6,17+a] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 13 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 6 := by simpa using heq1
  have hz1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (14+2*a) a2 0 1 z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 17+a := by omega
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem actual_two_thirteen_even_large_impossible
    (t L a : Nat) (d : Nat → Nat) (hL : 4 ≤ L) (ha : a < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [2,13,14+2*a]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hip
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hip
  change nextColumns q K 0 = 2 at h0
  change nextColumns q K 1 = 13 at h1
  have hdead : ∀ s, OverflowTail [13,14+2*a] s 11 1 1 → False := by
    intro s htail
    obtain ⟨v,z,_tail,_hs,_hv,hz,hy,hem,_hrest⟩ := overflow_uncons htail
    have hbound := growing_output_bounds 2 1 13 v z (by decide) hz hy hem
    omega
  have ho := short_forward_nongrowing 2 [13,14+2*a] (by decide) (by decide)
    hdead q K hadm (by change 3 ≤ K; exact hK) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [2,13,14+2*a] hadm hK ho hip
  have hsource := two_thirteen_even_large_nongrowing_source a ha _ hno
  exact actual_one_six_large_impossible (t-1) K (17+a) e
    (by omega) (by omega) he hsource

theorem five_seven_fourteen_growing_impossible
    (s : List Nat) (h : OverflowTail [7,14] s 14 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  obtain ⟨hsource,hlow⟩ := growing_source_balance 5 2 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow,hsource] at hv2
  rw [hsource] at hy2
  have hbound := growing_output_bounds 2 z 14 b w hz hw hy2 hv2
  omega

theorem five_seven_fourteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [5,7,14] s 0 0) :
    s = [2,13,16] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 7 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 13 := by simpa using heq1
  have hz1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique 14 a2 1 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 16 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem actual_five_seven_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [5,7,14]) : False := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 5 [7,14] (by decide) (by decide)
    five_seven_fourteen_growing_impossible q K hadm
    (by change 3 ≤ K; exact hK) hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 3 [5,7,14] hadm hK ho hip
  have hsource := five_seven_fourteen_nongrowing_source _ hno
  exact actual_two_thirteen_even_large_impossible (t-1) K 1 e
    (by omega) (by decide) he hsource

theorem five_seven_nine_nongrowing_source
    (s : List Nat) (h : NoOverflow [5,7,9] s 0 0) :
    s = [2,13,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0' : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 7 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 13 := by simpa using heq1
  have hz1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  have h2 : a2 = 14 := by
    have hlow := Nat.mod_add_div (a2+1) 10
    have hhigh := Nat.mod_add_div (a2+z2) 10
    simp only [SevenColumn.carry] at hy2
    simp only [SevenColumn.lowDigit] at hv2
    have hcarry : (a2+1)/10 = 1 := by omega
    rw [hcarry] at hlow
    rw [hy2] at hhigh
    omega
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

theorem ten_fifteen_growing_impossible
    (u v w : Nat) (s : List Nat)
    (h : OverflowTail [15,u,v,w] s 9 0 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hz1 : z = 1 := by
    simp only [SevenColumn.carry] at hy
    omega
  rw [hz1] at hv
  simp only [SevenColumn.lowDigit,Nat.add_zero] at hv
  have hmod := Nat.mod_lt a (by decide : 0 < 10)
  omega

theorem ten_fifteen_nine_eight_nongrowing_source
    (s : List Nat) (h : NoOverflow [10,15,9,8] s 0 0) :
    s = [5,7,9,14] ∨ s = [5,7,14,13] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 10 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 5 := by simpa using heq0
  have hz0' : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0'] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 15 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 7 := by simpa using heq1
  have hz1' : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1'] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨hz2',hcases⟩ := nine_zero_one_cases a2 z2 ha2 hz2 hy2 hv2
  rw [hz2'] at tail2
  rcases hcases with h2 | h2
  · have hlow2 : SevenColumn.carry a2 0 = 0 := by
      simp only [h2,SevenColumn.carry]
    rw [hlow2] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 8 a3 0 1 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
    have h3 : a3 = 14 := by simpa using heq3
    cases tail3
    left
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]
  · have hlow2 : SevenColumn.carry a2 0 = 1 := by
      simp only [h2,SevenColumn.carry]
    rw [hlow2] at tail2
    obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
    obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 8 a3 1 1 z3
      (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
    have h3 : a3 = 13 := by simpa using heq3
    cases tail3
    right
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

def FiveSevenNineNongrowingPorts (q : Nat → Nat) (K : Nat) : Prop :=
  DecimalDigits.carry q (K-1) = 0 ∧ DecimalDigits.carry q (K-2) = 1 ∧
    DecimalDigits.carry q (K-3) = 1 ∧ DecimalDigits.carry q (K-4) = 0 ∧
    DecimalDigits.carry q 1 = 0 ∧ DecimalDigits.carry q 2 = 0 ∧
    DecimalDigits.carry q 3 = 0 ∧ DecimalDigits.carry q 4 = 1 ∧
    SevenColumn.carry (q 3) 0 = 1

theorem five_seven_nine_nongrowing_ports
    (q : Nat → Nat) (K : Nat) (hadm : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [10,15,9,8])
    (hsource : wordPrefix q 4 = [5,7,9,14]) :
    FiveSevenNineNongrowingPorts q K := by
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hsource
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hsource
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hsource
  have h3 := congrArg (fun s : List Nat => s.getD 3 0) hsource
  change q 0 = 5 at h0
  change q 1 = 7 at h1
  change q 2 = 9 at h2
  change q 3 = 14 at h3
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 0 = 10 at he0
  change nextColumns q K 1 = 15 at he1
  change nextColumns q K 2 = 9 at he2
  change nextColumns q K 3 = 8 at he3
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0+0)/10 = 0
    rw [h0]
  have hc2 : DecimalDigits.carry q 2 = 0 := by
    change (q 1+DecimalDigits.carry q 1)/10 = 0
    rw [h1,hc1]
  have hc3 : DecimalDigits.carry q 3 = 0 := by
    change (q 2+DecimalDigits.carry q 2)/10 = 0
    rw [h2,hc2]
  have hc4 : DecimalDigits.carry q 4 = 1 := by
    change (q 3+DecimalDigits.carry q 3)/10 = 1
    rw [h3,hc3]
  have hb1 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-1) (by omega)
  have hb2 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-2) (by omega)
  have hb3 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-3) (by omega)
  have hb4 := DecimalDigits.carry_bounded q K hadm.2.2.1 (K-4) (by omega)
  have hi2 : K-1-1 = K-2 := by omega
  have hi3 : K-1-2 = K-3 := by omega
  have hi4 : K-1-3 = K-4 := by omega
  have em0 := folded_emission_no_overflow q K 0 (by omega) hadm.2.2.2.1 ho
  change nextColumns q K 0 = (q 0+0)%10 + (q 0+DecimalDigits.carry q (K-1))%10 at em0
  rw [he0,h0] at em0
  have hr1 : DecimalDigits.carry q (K-1) = 0 := by omega
  have em1 := folded_emission_no_overflow q K 1 (by omega) hadm.2.2.2.1 ho
  rw [hi2,he1,h1,hc1] at em1
  have hr2 : DecimalDigits.carry q (K-2) = 1 := by omega
  have em2 := folded_emission_no_overflow q K 2 (by omega) hadm.2.2.2.1 ho
  rw [hi3,he2,h2,hc2] at em2
  have hr3 : DecimalDigits.carry q (K-3) = 1 := by omega
  have em3 := folded_emission_no_overflow q K 3 (by omega) hadm.2.2.2.1 ho
  rw [hi4,he3,h3,hc3] at em3
  have hr4 : DecimalDigits.carry q (K-4) = 0 := by omega
  have hterminal : SevenColumn.carry (q 3) 0 = 1 := by
    change (q 3+0)/10 = 1
    rw [h3]
  exact ⟨hr1,hr2,hr3,hr4,hc1,hc2,hc3,hc4,hterminal⟩

theorem actual_ten_fifteen_nine_eight_nongrowing_predecessor
    (t L : Nat) (d : Nat → Nat) (hL : 7 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,15,9,8]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      wordPrefix (columnSum e K) 4 = [5,7,9,14] ∧
      FiveSevenNineNongrowingPorts (columnSum e K) K := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have hadm : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 6 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) hip
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hip
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hip
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hip
  change nextColumns q K 0 = 10 at he0
  change nextColumns q K 1 = 15 at he1
  change nextColumns q K 2 = 9 at he2
  change nextColumns q K 3 = 8 at he3
  have hip5 : wordPrefix (nextColumns q K) 5 =
      [10,15,9,8,nextColumns q K 4] := by
    rw [prefix_five,he0,he1,he2,he3]
  have ho := five_forward_nongrowing 10 15 9 8 (nextColumns q K 4) 9 0
    (by decide) (by decide)
    (ten_fifteen_growing_impossible 9 8 (nextColumns q K 4))
    q K hadm (by omega) hip5
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [10,15,9,8] hadm (by omega) ho hip
  have hsource : wordPrefix q 4 = [5,7,9,14] := by
    rcases ten_fifteen_nine_eight_nongrowing_source _ hno with hs | hs
    · exact hs
    · have hshort := first_three_of_four q 5 7 14 13 hs
      exact False.elim (actual_five_seven_fourteen_impossible (t-1) K e
        (by omega) he hshort)
  have hports := five_seven_nine_nongrowing_ports q K hadm (by omega) ho hip hsource
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,hsource,hports⟩

#print axioms one_six_large_growing_impossible
#print axioms actual_one_six_large_impossible
#print axioms two_thirteen_even_large_nongrowing_source
#print axioms actual_two_thirteen_even_large_impossible
#print axioms five_seven_fourteen_growing_impossible
#print axioms five_seven_fourteen_nongrowing_source
#print axioms actual_five_seven_fourteen_impossible
#print axioms five_seven_nine_nongrowing_source
#print axioms ten_fifteen_growing_impossible
#print axioms ten_fifteen_nine_eight_nongrowing_source
#print axioms five_seven_nine_nongrowing_ports
#print axioms actual_ten_fifteen_nine_eight_nongrowing_predecessor

end Actual196TwoFourteenOuterAncestry
