import P196.Actual196TwoFourteenPZeroAOneNineNineEleven

/-!
New actual-history restrictions downstream of the SAME source-nine arm.
The accepted parent and both original source choices remain unchanged.
This candidate retains the exceptional source-nine alternatives explicitly.
It has not been compiled. No global decimal196 or complete branch exclusion
is asserted. The generic three-column adapter is derived from the public
four-column relation; its implementation carries no new mathematical credit.
-/
namespace Actual196TwoFourteenPZeroAOne

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneLowFourStepMode
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem three_nongrowing_actual_relation
    (t L u v w : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [u,v,w])
    (hmode : ∀ q K, Admissible K q → 3 ≤ K →
      wordPrefix (nextColumns q K) 3 = [u,v,w] →
      DecimalDigits.carry q K = 0) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [u,v,w] (wordPrefix (columnSum e K) 3) 0 0 := by
  have ht := actual_width_four_positive t L d hL hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := hmode q K ha hK hip
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,
    nongrowing_prefix q K 3 [u,v,w] ha hK ho hip⟩

private theorem nongrowing_zero_zero_boundary
    (a z : Nat) (hy : SevenColumn.carry a z = 0)
    (hv : 0 = lowDigit a 0 + lowDigit a z) :
    a = 0 ∧ z = 0 ∧ SevenColumn.carry a 0 = 0 := by
  have hm0 := Nat.mod_add_div a 10
  have hm1 := Nat.mod_add_div (a+z) 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv ⊢
  omega

private theorem nongrowing_zero_one_boundary
    (a z : Nat) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 0 = lowDigit a 0 + lowDigit a z) :
    a = 10 ∧ z = 0 ∧ SevenColumn.carry a 0 = 1 := by
  have hm0 := Nat.mod_add_div a 10
  have hm1 := Nat.mod_add_div (a+z) 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv ⊢
  omega

private theorem nine_lower_zero_choices
    (a z : Nat) (_ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 0)
    (hv : 9 = lowDigit a 1 + lowDigit a z) :
    z = 0 ∧ (a = 4 ∨ a = 9) := by
  have hm0 := Nat.mod_add_div (a+1) 10
  have hm1 := Nat.mod_add_div (a+z) 10
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv
  omega

private theorem seven_zero_bit_nongrowing_source
    (z : Nat) (hz : z < 2)
    (s : List Nat) (h : NoOverflow [7,0,1+5*z] s 0 0) :
    s = [3,10,2*z] := by
  have hbit : z = 0 ∨ z = 1 := by omega
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique (7) a0 (0) (0) z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 3 := by
    simpa using heq0
  have hz0eq : z0 = 1 := by
    simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,_ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hz1eq,hlow1⟩ := nongrowing_zero_one_boundary a1 z1 hz1 hy1 hv1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (1+5*z) a2 (1) (0) z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 2*z := by
    rcases hbit with rfl | rfl <;> simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

private theorem fourteen_zero_bit_nongrowing_source
    (z : Nat) (hz : z < 2)
    (s : List Nat) (h : NoOverflow [14,0,3+9*z] s 0 0) :
    s = [7,0,1+5*z] := by
  have hbit : z = 0 ∨ z = 1 := by omega
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique (14) a0 (0) (0) z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 7 := by
    simpa using heq0
  have hz0eq : z0 = 0 := by
    simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,_ha1,_hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hz1eq,hlow1⟩ := nongrowing_zero_zero_boundary a1 z1 hy1 hv1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (3+9*z) a2 (0) (0) z2
    (by omega) (by omega) (by omega) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 1+5*z := by
    rcases hbit with rfl | rfl <;> simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

private theorem seven_four_sixteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [7,4,16] s 0 0) :
    s = [3,12,7] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique (7) a0 (0) (0) z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 3 := by
    simpa using heq0
  have hz0eq : z0 = 1 := by
    simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (4) a1 (0) (1) z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 12 := by
    simpa using heq1
  have hz1eq : z1 = 0 := by
    simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (16) a2 (1) (0) z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 7 := by
    simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

private theorem fourteen_nine_twelve_nongrowing_source
    (s : List Nat) (h : NoOverflow [14,9,12] s 0 0) :
    s = [7,4,16] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique (14) a0 (0) (0) z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 7 := by
    simpa using heq0
  have hz0eq : z0 = 0 := by
    simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hz1eq,hlow1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique (12) a2 (0) (1) z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 16 := by
    simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

private theorem five_five_three_fourteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [5,5,3,14] s 0 0) :
    s = [2,12,11,6] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique (5) a0 (0) (0) z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by
    simpa using heq0
  have hz0eq : z0 = 1 := by
    simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (5) a1 (0) (1) z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 12 := by
    simpa using heq1
  have hz1eq : z1 = 1 := by
    simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (3) a2 (1) (1) z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 11 := by
    simpa using heq2
  have hz2eq : z2 = 0 := by
    simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique (14) a3 (1) (0) z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 6 := by
    simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

private theorem two_twelve_eleven_six_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,12,11,6] s 0 0) :
    s = [1,6,5,13] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique (2) a0 (0) (0) z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by
    simpa using heq0
  have hz0eq : z0 = 0 := by
    simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (12) a1 (0) (0) z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 6 := by
    simpa using heq1
  have hz1eq : z1 = 0 := by
    simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (11) a2 (0) (0) z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 5 := by
    simpa using heq2
  have hz2eq : z2 = 1 := by
    simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique (6) a3 (0) (1) z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 13 := by
    simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

private theorem two_twelve_eleven_four_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,12,11,4] s 0 0) :
    s = [1,6,5,12] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique (2) a0 (0) (0) z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by
    simpa using heq0
  have hz0eq : z0 = 0 := by
    simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (12) a1 (0) (0) z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 6 := by
    simpa using heq1
  have hz1eq : z1 = 0 := by
    simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (11) a2 (0) (0) z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 5 := by
    simpa using heq2
  have hz2eq : z2 = 1 := by
    simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique (4) a3 (0) (1) z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 12 := by
    simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

private theorem three_ten_nongrowing_source
    (v : Nat) (s : List Nat) (h : NoOverflow [3,10,v] s 0 0) :
    ∃ w, s = [1,15,w] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 3 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0eq : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 10 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 15 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,_z2,_s3,hs2,_ha2,_hz2,_hy2,_hv2,tail2⟩ := nongrowing_uncons tail1
  cases tail2
  exact ⟨a2,by rw [hs0,hs1,hs2,h0,h1]⟩

private theorem three_ten_small_growing_impossible
    (v : Nat) (hvsmall : v < 6) (s : List Nat)
    (h : OverflowTail [10,v] s 12 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  obtain ⟨heq,hlow⟩ := growing_source_balance 3 7 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow,heq] at hv2
  rw [heq] at hy2
  have hb := growing_output_bounds 7 z v b w hz hw hy2 hv2
  omega

private theorem seven_zero_growing_impossible
    (v : Nat) (s : List Nat) (h : OverflowTail [0,v] s 16 1 1) :
    False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons h
  have hb := growing_output_bounds 7 1 0 a z (by decide) hz hy hv
  omega

private theorem two_twelve_growing_impossible
    (v w : Nat) (s : List Nat)
    (h : OverflowTail [12,v,w] s 11 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
  have hbit : z = 0 ∨ z = 1 := by omega
  have hm := Nat.mod_lt (a+1) (by decide : 0 < 10)
  rcases hbit with rfl | rfl <;>
    simp only [SevenColumn.lowDigit] at hv <;> omega

private theorem one_six_five_high_growing_impossible
    (v : Nat) (hvlarge : 11 ≤ v) (s : List Nat)
    (h : OverflowTail [6,5,v] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail
  obtain ⟨c,r,_s3,_hs3,_hc,hr,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 5 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow1,heq1] at hv2
  rw [heq1] at hy2
  obtain ⟨heq2,hlow2⟩ := growing_zero_balance 5 z b w r
    hz hb hw hr hy2 hv2 hy3
  rw [hlow1,hlow2,heq2] at hv3
  rw [heq2] at hy3
  have hbound := growing_output_bounds 0 w v c r hw hr hy3 hv3
  omega

theorem actual_three_ten_small_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 4 ≤ L) (hv : v < 6)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [3,10,v]) : False := by
  have hmode : ∀ q K, Admissible K q → 3 ≤ K →
      wordPrefix (nextColumns q K) 3 = [3,10,v] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hprefix
    exact short_forward_nongrowing 3 [10,v] (by decide) (by decide)
      (three_ten_small_growing_impossible v hv) q K ha
      (by change 3 ≤ K; omega) hprefix
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    three_nongrowing_actual_relation t L 3 10 v d hL hd hp hmode
  obtain ⟨w,hs⟩ := three_ten_nongrowing_source v _ hno
  have h0 := congrArg (fun l : List Nat => l.getD 0 0) hs
  have h1 := congrArg (fun l : List Nat => l.getD 1 0) hs
  change columnSum e K 0 = 1 at h0
  change columnSum e K 1 = 15 at h1
  have ht := actual_width_four_positive (t-1) K e (by omega) he
  exact Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
    (t-1) K e ht (by omega) he h0 (by omega)

theorem actual_seven_zero_bit_impossible
    (t L z : Nat) (d : Nat → Nat) (hL : 4 ≤ L) (hz : z < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [7,0,1+5*z]) : False := by
  have hmode : ∀ q K, Admissible K q → 3 ≤ K →
      wordPrefix (nextColumns q K) 3 = [7,0,1+5*z] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hprefix
    exact short_forward_nongrowing 7 [0,1+5*z] (by decide) (by decide)
      (seven_zero_growing_impossible (1+5*z)) q K ha
      (by change 3 ≤ K; omega) hprefix
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    three_nongrowing_actual_relation t L 7 0 (1+5*z) d hL hd hp hmode
  have hs := seven_zero_bit_nongrowing_source z hz _ hno
  exact actual_three_ten_small_impossible (t-1) K (2*z) e
    (by omega) (by omega) he hs

theorem actual_fourteen_zero_three_plus_impossible
    (t L z : Nat) (d : Nat → Nat) (hL : 4 ≤ L) (hz : z < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [14,0,3+9*z]) : False := by
  have hmode : ∀ q K, Admissible K q → 3 ≤ K →
      wordPrefix (nextColumns q K) 3 = [14,0,3+9*z] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha _hK hprefix
    have hh := congrArg (fun l : List Nat => l.getD 0 0) hprefix
    change nextColumns q K 0 = 14 at hh
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    three_nongrowing_actual_relation t L 14 0 (3+9*z) d hL hd hp hmode
  have hs := fourteen_zero_bit_nongrowing_source z hz _ hno
  exact actual_seven_zero_bit_impossible (t-1) K z e (by omega) hz he hs

theorem actual_seven_four_sixteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [7,4,16]) : False := by
  have hmode : ∀ q K, Admissible K q → 3 ≤ K →
      wordPrefix (nextColumns q K) 3 = [7,4,16] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hprefix
    exact short_forward_nongrowing 7 [4,16] (by decide) (by decide)
      (Actual196FourteenSourceNineReturnSlice.seven_four_growing_impossible 16)
      q K ha (by change 3 ≤ K; omega) hprefix
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    three_nongrowing_actual_relation t L 7 4 16 d hL hd hp hmode
  have hs := seven_four_sixteen_nongrowing_source _ hno
  exact Actual196FourteenSourceNineReturnSlice.actual_three_twelve_small_impossible
    (t-1) K 7 e (by omega) (by decide) he hs

theorem actual_fourteen_nine_twelve_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [14,9,12]) : False := by
  have hmode : ∀ q K, Admissible K q → 3 ≤ K →
      wordPrefix (nextColumns q K) 3 = [14,9,12] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha _hK hprefix
    have hh := congrArg (fun l : List Nat => l.getD 0 0) hprefix
    change nextColumns q K 0 = 14 at hh
    exact forward_head_gt_ten_nongrowing q K ha (by omega)
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    three_nongrowing_actual_relation t L 14 9 12 d hL hd hp hmode
  have hs := fourteen_nine_twelve_nongrowing_source _ hno
  exact actual_seven_four_sixteen_impossible (t-1) K e (by omega) he hs

theorem five_five_three_growing_prefix
    (v : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [5,5,3,v]) :
    ∃ p z, p < 2 ∧ z < 2 ∧ (p = 1 → z = 1) ∧
      wordPrefix q 3 = [14,9*p,3+9*z] := by
  obtain ⟨h0,tail0⟩ := growing_four_frame 5 5 3 v
    (by decide) (by decide) q K ha hK ho hp
  obtain ⟨a,p,_s1,hs0,ha0,hpbit,hy0,hv0,tail1⟩ := overflow_uncons tail0
  obtain ⟨b,z,_s2,hs1,hb,hz,hy1,hv1,tail2⟩ := overflow_uncons tail1
  obtain ⟨r,hr,hreverse⟩ := tail2.outer_carry
  obtain ⟨haeq0,hlow0⟩ := growing_zero_balance 5 1 a p z
    (by decide) ha0 hpbit hz hy0 hv0 hy1
  have haeq : a = 9*p := by simpa using haeq0
  rw [hlow0,haeq] at hv1
  rw [haeq] at hy1
  obtain ⟨hbeq,_hlow1⟩ := growing_source_balance 0 3 p b z r
    (by decide) (by decide) hpbit hb hz hr
    (by simpa only [Nat.zero_add] using hy1)
    (by simpa only [Nat.zero_add] using hv1) hreverse
  have hcorrelation : p = 1 → z = 1 := by
    intro hpone
    simp only [hpone,SevenColumn.carry] at hy1
    omega
  have hs : segment q 1 3 = a :: b :: _s2 := by rw [hs0,hs1]
  have h1 := congrArg (fun l : List Nat => l.getD 0 0) hs
  have h2 := congrArg (fun l : List Nat => l.getD 1 0) hs
  change q 1 = a at h1
  change q 2 = b at h2
  refine ⟨p,z,hpbit,hz,hcorrelation,?_⟩
  change [q 0,q 1,q 2] = [14,9*p,3+9*z]
  rw [h0,h1,h2,haeq,hbeq]

theorem actual_five_five_three_nongrowing_predecessor
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,5,3,v]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [5,5,3,v] (wordPrefix (columnSum e K) 4) 0 0 := by
  have ht := actual_width_four_positive t L d (by omega) hd
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by unfold nextWidth; split <;> omega
  have hK : 4 ≤ K := by omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho : DecimalDigits.carry q K = 0 := by
    by_cases hzero : DecimalDigits.carry q K = 0
    · exact hzero
    · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      have hone : DecimalDigits.carry q K = 1 := by omega
      obtain ⟨p,z,hpbit,hz,hcorr,hs⟩ :=
        five_five_three_growing_prefix v q K ha hK hone hip
      have hpchoice : p = 0 ∨ p = 1 := by omega
      rcases hpchoice with hpzero | hpone
      · have hs0 : wordPrefix q 3 = [14,0,3+9*z] := by simpa [hpzero] using hs
        exact False.elim (actual_fourteen_zero_three_plus_impossible
          (t-1) K z e hK hz he hs0)
      · have hzone := hcorr hpone
        have hs1 : wordPrefix q 3 = [14,9,12] := by simpa [hpone,hzone] using hs
        exact False.elim (actual_fourteen_nine_twelve_impossible
          (t-1) K e hK he hs1)
  have hKL : K = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKL,hwidth,hcols,ho,
    nongrowing_prefix q K 4 [5,5,3,v] ha hK ho hip⟩

theorem actual_one_six_five_high_impossible
    (t L v : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hv : 11 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,6,5,v]) : False := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun l : List Nat => l.getD 0 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hw,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hw
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hz := short_forward_nongrowing 1 [6,5,v] (by decide) (by decide)
    (one_six_five_high_growing_impossible v hv) q K ha
    (by change 4 ≤ K; omega) hip
  omega

private theorem two_twelve_eleven_even_nongrowing_source
    (e : Nat) (he : e < 2)
    (s : List Nat) (h : NoOverflow [2,12,11,4+2*e] s 0 0) :
    s = [1,6,5,12+e] := by
  have hbit : e = 0 ∨ e = 1 := by omega
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique (2) a0 (0) (0) z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by
    simpa using heq0
  have hz0eq : z0 = 0 := by
    simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (12) a1 (0) (0) z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 6 := by
    simpa using heq1
  have hz1eq : z1 = 0 := by
    simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (11) a2 (0) (0) z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 5 := by
    simpa using heq2
  have hz2eq : z2 = 1 := by
    simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique (4+2*e) a3 (0) (1) z3
    (by omega) (by omega) (by omega) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 12+e := by
    rcases hbit with rfl | rfl <;> simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem actual_two_twelve_eleven_even_impossible
    (t L e : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (he : e < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,12,11,4+2*e]) : False := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [2,12,11,4+2*e] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hprefix
    exact short_forward_nongrowing 2 [12,11,4+2*e] (by decide) (by decide)
      (two_twelve_growing_impossible 11 (4+2*e)) q K ha
      (by change 4 ≤ K; omega) hprefix
  obtain ⟨f,K,hf,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 2 12 11 (4+2*e) d hL hd hp hmode
  have hs := two_twelve_eleven_even_nongrowing_source e he _ hno
  exact actual_one_six_five_high_impossible (t-1) K (12+e) f
    (by omega) (by omega) hf hs

theorem actual_five_five_three_fourteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,5,3,14]) : False := by
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_five_five_three_nongrowing_predecessor t L 14 d hL hd hp
  have hs := five_five_three_fourteen_nongrowing_source _ hno
  exact actual_two_twelve_eleven_even_impossible (t-1) K 1 e
    (by omega) (by decide) he (by simpa using hs)

private theorem five_five_three_nine_nongrowing_choices
    (s : List Nat) (h : NoOverflow [5,5,3,9] s 0 0) :
    s = [2,12,11,4] ∨ s = [2,12,11,9] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 5 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0eq : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 5 a1 0 1 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 12 := by simpa using heq1
  have hz1eq : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 3 a2 1 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 11 := by simpa using heq2
  have hz2eq : z2 = 0 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨_hz3eq,hchoice⟩ := nine_lower_zero_choices a3 z3 ha3 hz3 hy3 hv3
  cases tail3
  rcases hchoice with h4 | h9
  · left
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h4]
  · right
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h9]

private theorem two_twelve_eleven_nine_nongrowing_choices
    (s : List Nat) (h : NoOverflow [2,12,11,9] s 0 0) :
    s = [1,6,5,9] ∨ s = [1,6,5,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 12 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 6 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 11 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 5 := by simpa using heq2
  have hz2eq : z2 = 1 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨b,hb,heq3,_hz3eq,_hlow3⟩ :=
    Actual196FourteenSourceEighteenModes.nine_upper_one_boundary
      a3 z3 ha3 hz3 hy3 hv3
  have hbit : b = 0 ∨ b = 1 := by omega
  cases tail3
  rcases hbit with hb0 | hb1
  · have h3 : a3 = 9 := by simpa [hb0] using heq3
    left
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]
  · have h3 : a3 = 14 := by simpa [hb1] using heq3
    right
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

def FiveFiveThreeNineEarlierHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K f H,
    SameNongrowingFourStep t L d e K [5,5,3,9] [2,12,11,9] ∧
    SameNongrowingFourStep (t-1) K e f H [2,12,11,9] [1,6,5,9] ∧
    5 ≤ H

theorem actual_five_five_three_nine_earlier_history
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [5,5,3,9]) :
    FiveFiveThreeNineEarlierHistory t L d := by
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_five_five_three_nongrowing_predecessor t L 9 d hL hd hp
  have hs : wordPrefix (columnSum e K) 4 = [2,12,11,9] := by
    rcases five_five_three_nine_nongrowing_choices _ hno with h4 | h9
    · exact False.elim (actual_two_twelve_eleven_even_impossible
        (t-1) K 0 e (by omega) (by decide) he (by simpa using h4))
    · exact h9
  have hmode : ∀ q J, Admissible J q → 4 ≤ J →
      wordPrefix (nextColumns q J) 4 = [2,12,11,9] →
      DecimalDigits.carry q J = 0 := by
    intro q J ha hJ hprefix
    exact short_forward_nongrowing 2 [12,11,9] (by decide) (by decide)
      (two_twelve_growing_impossible 11 9) q J ha
      (by change 4 ≤ J; omega) hprefix
  obtain ⟨f,H,hf,hHK,hw2,hcols2,ho2,hno2⟩ :=
    actual_nongrowing_four_relation (t-1) K 2 12 11 9 e (by omega) he hs hmode
  have hs2 : wordPrefix (columnSum f H) 4 = [1,6,5,9] := by
    rcases two_twelve_eleven_nine_nongrowing_choices _ hno2 with h9 | h14
    · exact h9
    · exact False.elim (actual_one_six_five_high_impossible
        ((t-1)-1) H 14 f (by omega) (by decide) hf h14)
  exact ⟨e,K,f,H,⟨he,hKL,hw,hcols,ho,hp,hs,hno⟩,
    ⟨hf,hHK,hw2,hcols2,ho2,hs,hs2,hno2⟩,by omega⟩

theorem five_five_three_nine_history_preserves_first_step
    (t L : Nat) (d : Nat → Nat)
    (history : FiveFiveThreeNineEarlierHistory t L d) :
    ∃ e K, SameNongrowingFourStep t L d e K [5,5,3,9] [2,12,11,9] := by
  obtain ⟨e,K,_f,_H,hfirst,_hsecond,_hH⟩ := history
  exact ⟨e,K,hfirst⟩

/- Exact private utility copy from native parent TenNineOne source e9035877021a99114f7eb46082e5e1437416d9d9.
   No new mathematical credit. -/
private theorem ten_head_growing_four_frame
    (a b c : Nat) (q : Nat → Nat) (K : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 1)
    (hp : wordPrefix (nextColumns q K) 4 = [10,a,b,c]) :
    q 0 = 9 ∧ OverflowTail [a,b,c] (segment q 1 3) 9 0 1 := by
  have htail := actual_overflowTail q K 1 3 ha (by decide) (by omega) ho
  have hidx : K-1+1 = K := by omega
  rw [Nat.sub_self,hidx,ho] at htail
  change OverflowTail (segment (nextColumns q K) 1 3) (segment q 1 3)
    (q 0) (SevenColumn.carry (q 0) 0) 1 at htail
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change nextColumns q K 0 = 10 at hhead
  have hemit := folded_emission_overflow q K 0 ha.1 ho
  have hout : nextColumns q K 0 = 1 + SevenColumn.lowDigit (q 0) 0 := by
    simpa only [Nat.sub_zero,extended,Nat.lt_irrefl,if_false,ho,
      DecimalDigits.carry,SevenColumn.lowDigit,Nat.add_comm] using hemit
  have hq0 : q 0 < 19 := by have h := ha.2.2.1 0 ha.1; omega
  have hzero : q 0 = 9 := by
    change nextColumns q K 0 = 1+(q 0)%10 at hout
    have hdiv := Nat.mod_add_div (q 0) 10
    omega
  have hrest := congrArg List.tail hp
  change segment (nextColumns q K) 1 3 = [a,b,c] at hrest
  rw [hrest,hzero] at htail
  change OverflowTail [a,b,c] (segment q 1 3) 9 0 1 at htail
  exact ⟨hzero,htail⟩


private theorem ten_ten_seven_nine_nongrowing_choices
    (s : List Nat) (h : NoOverflow [10,10,7,9] s 0 0) :
    s = [5,5,3,9] ∨ s = [5,5,3,14] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 10 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 5 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 10 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 5 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 7 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 3 := by simpa using heq2
  have hz2eq : z2 = 1 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨b,hb,heq3,_hz3eq,_hlow3⟩ :=
    Actual196FourteenSourceEighteenModes.nine_upper_one_boundary
      a3 z3 ha3 hz3 hy3 hv3
  have hbit : b = 0 ∨ b = 1 := by omega
  cases tail3
  rcases hbit with hb0 | hb1
  · have h3 : a3 = 9 := by simpa [hb0] using heq3
    left
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]
  · have h3 : a3 = 14 := by simpa [hb1] using heq3
    right
    rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

private theorem ten_ten_seven_nine_forward_nongrowing
    (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 4 ≤ K)
    (hp : wordPrefix (nextColumns q K) 4 = [10,10,7,9]) :
    DecimalDigits.carry q K = 0 := by
  by_cases hzero : DecimalDigits.carry q K = 0
  · exact hzero
  · have hb := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
    have hone : DecimalDigits.carry q K = 1 := by omega
    obtain ⟨_h0,htail⟩ := ten_head_growing_four_frame 10 7 9 q K ha hK hone hp
    obtain ⟨a,z,_s1,_hs,_ha,hz,hy,hv,_tail⟩ := overflow_uncons htail
    have hz1 : z = 1 := by
      simp only [SevenColumn.carry] at hy
      omega
    have hm := Nat.mod_lt a (by decide : 0 < 10)
    rw [hz1] at hv
    simp only [SevenColumn.lowDigit] at hv
    omega

def TenTenSevenNineEarlierHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K, SameNongrowingFourStep t L d e K [10,10,7,9] [5,5,3,9] ∧
    FiveFiveThreeNineEarlierHistory (t-1) K e

theorem actual_ten_ten_seven_nine_earlier_history
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [10,10,7,9]) :
    TenTenSevenNineEarlierHistory t L d := by
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 10 10 7 9 d hL hd hp
      ten_ten_seven_nine_forward_nongrowing
  have hs : wordPrefix (columnSum e K) 4 = [5,5,3,9] := by
    rcases ten_ten_seven_nine_nongrowing_choices _ hno with h9 | h14
    · exact h9
    · exact False.elim (actual_five_five_three_fourteen_impossible
        (t-1) K e (by omega) he h14)
  have hnew := actual_five_five_three_nine_earlier_history
    (t-1) K e (by omega) he hs
  exact ⟨e,K,⟨he,hKL,hw,hcols,ho,hp,hs,hno⟩,hnew⟩

private theorem one_two_eight_seventeen_growing_source
    (s : List Nat) (h : OverflowTail [2,8,17] s 10 1 1) :
    ∃ p, p < 2 ∧ s = [1+9*p,7,9] := by
  obtain ⟨a,p,_s1,hs0,ha,hp,hy0,hv0,tail1⟩ := overflow_uncons h
  obtain ⟨b,z,_s2,hs1,hb,hz,hy1,hv1,tail2⟩ := overflow_uncons tail1
  obtain ⟨c,r,_s3,hs2,hc,hr,hy2,hv2,tail3⟩ := overflow_uncons tail2
  obtain ⟨haeq,hlow0⟩ := growing_source_balance 1 1 1 a p z
    (by decide) (by decide) (by decide) ha hp hz hy0 hv0 hy1
  rw [hlow0,haeq] at hv1
  rw [haeq] at hy1
  obtain ⟨hbeq,hlow1⟩ := growing_source_balance 1 7 p b z r
    (by decide) (by decide) hp hb hz hr hy1 hv1 hy2
  rw [hlow0,hlow1,hbeq] at hv2
  rw [hbeq] at hy2
  have hz0 : z = 0 := by
    have hbit : z = 0 ∨ z = 1 := by omega
    have hrbit : r = 0 ∨ r = 1 := by omega
    have hm := Nat.mod_lt (c+1) (by decide : 0 < 10)
    rcases hbit with hz0 | hz1
    · exact hz0
    · rcases hrbit with rfl | rfl <;>
        simp only [hz1,SevenColumn.lowDigit] at hv2 <;> omega
  have hr1 : r = 1 := by
    have hrbit : r = 0 ∨ r = 1 := by omega
    have hm := Nat.mod_lt c (by decide : 0 < 10)
    rcases hrbit with hr0 | hr1
    · simp only [hz0,hr0,SevenColumn.lowDigit] at hv2
      omega
    · exact hr1
  have hceq : c = 9 := by
    have hm := Nat.mod_add_div c 10
    simp only [hz0,hr1,SevenColumn.lowDigit] at hv2
    omega
  cases tail3
  refine ⟨p,hp,?_⟩
  rw [hs0,hs1,hs2,haeq,hbeq,hceq,hz0]

def OneTwoEightSeventeenEarlierHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K p, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 5 ≤ K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 1 ∧ p < 2 ∧
    wordPrefix (columnSum e K) 4 = [10,1+9*p,7,9] ∧
    OverflowTail [2,8,17] (segment (columnSum e K) 1 3) 10 1 1 ∧
    (p = 1 → TenTenSevenNineEarlierHistory (t-1) K e)

theorem actual_one_two_eight_seventeen_earlier_history
    (t L : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,2,8,17]) :
    OneTwoEightSeventeenEarlierHistory t L d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hhead := congrArg (fun l : List Nat => l.getD 0 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hw,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hw
  change DecimalDigits.carry q K = 1 at ho
  have hKL : K+1 = L := by simpa [nextWidth,ho] using hw
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨h0,htail⟩ := growing_four_frame 1 2 8 17
    (by decide) (by decide) q K ha (by omega) ho hip
  obtain ⟨p,hpbit,hs⟩ := one_two_eight_seventeen_growing_source _ htail
  have h1 := congrArg (fun l : List Nat => l.getD 0 0) hs
  have h2 := congrArg (fun l : List Nat => l.getD 1 0) hs
  have h3 := congrArg (fun l : List Nat => l.getD 2 0) hs
  change q 1 = 1+9*p at h1
  change q 2 = 7 at h2
  change q 3 = 9 at h3
  have hs4 : wordPrefix q 4 = [10,1+9*p,7,9] := by
    rw [prefix_four,h0,h1,h2,h3]
  have hnext : p = 1 → TenTenSevenNineEarlierHistory (t-1) K e := by
    intro hpone
    exact actual_ten_ten_seven_nine_earlier_history (t-1) K e
      (by omega) he (by simpa [hpone] using hs4)
  exact ⟨e,K,p,he,hKL,by omega,hw,hcols,ho,hpbit,hs4,htail,hnext⟩

/- Exact private compatibility-corrected parent utility five_fifteen_source_boundary; source bf63f36822535a03a955efab1258b55210a4410a.
   Its original historical attribution is retained in the current parent ledger.
   Zero new mathematical credit for this copied declaration. -/
private theorem five_fifteen_source_boundary
    (p a z : Nat) (hp : p < 2) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry (5+9*p) z = p)
    (hv : 15 = lowDigit a p + lowDigit (5+9*p) z) :
    p = 0 ∧ z = 1 ∧ a = 9 ∧ SevenColumn.carry a p = 0 := by
  have hp' : p = 0 ∨ p = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  have hm0 := Nat.mod_add_div a 10
  have hm1 := Nat.mod_add_div (a+1) 10
  have hpzero : p = 0 := by
    rcases hp' with rfl | rfl
    · rfl
    · rcases hz' with rfl | rfl <;>
        simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv <;> omega
  have hzone : z = 1 := by
    rcases hz' with rfl | rfl
    · simp only [hpzero,SevenColumn.lowDigit] at hv
      omega
    · rfl
  have haeq : a = 9 := by
    simp only [hpzero,hzone,SevenColumn.lowDigit] at hv
    omega
  refine ⟨hpzero,hzone,haeq,?_⟩
  rw [haeq,hpzero]
  decide


/- Exact private compatibility-corrected parent utility two_four_seventeen_growing_impossible; source bf63f36822535a03a955efab1258b55210a4410a.
   Its original historical attribution is retained in the current parent ledger.
   Zero new mathematical credit for this copied declaration. -/
private theorem two_four_seventeen_growing_impossible
    (v : Nat) (s : List Nat)
    (h : OverflowTail [4,17,v] s 11 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  obtain ⟨heq,hlow⟩ := growing_source_balance 2 2 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow,heq] at hv2
  rw [heq] at hy2
  have hbound := growing_output_bounds 2 z 17 b w hz hw hy2 hv2
  omega


/- The same scalar argument as the attributed parent large-fourth lemma,
   now instantiated at the separate fourth-twelve boundary. -/
private theorem four_nine_fifteen_twelve_growing_impossible
    (s : List Nat) (h : OverflowTail [9,15,12] s 13 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail
  obtain ⟨c,r,_s3,_hs3,_hc,hr,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 4 5 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow1,heq1] at hv2
  rw [heq1] at hy2
  obtain ⟨_hz0,hw1,hb9,hlow2⟩ :=
    five_fifteen_source_boundary z b w hz hb hw hy2 hv2
  have hr1 : r = 1 := by
    rw [hb9,hw1] at hy3
    simp only [SevenColumn.carry] at hy3
    omega
  rw [hlow1,hlow2,hb9,hr1] at hv3
  have hmod := Nat.mod_lt (c+0) (by decide : 0 < 10)
  simp only [SevenColumn.lowDigit] at hv3
  omega

private theorem four_nine_fifteen_twelve_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,9,15,12] s 0 0) :
    s = [2,4,17,15] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique (4) a0 (0) (0) z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by
    simpa using heq0
  have hz0eq : z0 = 0 := by
    simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hz1eq,hlow1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (15) a2 (0) (1) z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 17 := by
    simpa using heq2
  have hz2eq : z2 = 1 := by
    simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique (12) a3 (1) (1) z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 15 := by
    simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

private theorem two_four_seventeen_fifteen_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,4,17,15] s 0 0) :
    s = [1,2,8,17] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique (2) a0 (0) (0) z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by
    simpa using heq0
  have hz0eq : z0 = 0 := by
    simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique (4) a1 (0) (0) z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 2 := by
    simpa using heq1
  have hz1eq : z1 = 0 := by
    simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique (17) a2 (0) (0) z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 8 := by
    simpa using heq2
  have hz2eq : z2 = 1 := by
    simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique (15) a3 (0) (1) z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 17 := by
    simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

def FourNineTwelveEarlierHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K f H,
    SameNongrowingFourStep t L d e K [4,9,15,12] [2,4,17,15] ∧
    SameNongrowingFourStep (t-1) K e f H [2,4,17,15] [1,2,8,17] ∧
    6 ≤ H ∧ OneTwoEightSeventeenEarlierHistory ((t-1)-1) H f

theorem actual_four_nine_fifteen_twelve_earlier_history
    (t L : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,9,15,12]) :
    FourNineTwelveEarlierHistory t L d := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [4,9,15,12] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hprefix
    exact short_forward_nongrowing 4 [9,15,12] (by decide) (by decide)
      four_nine_fifteen_twelve_growing_impossible q K ha
      (by change 4 ≤ K; omega) hprefix
  obtain ⟨e,K,he,hKL,hw,hcols,ho,hno⟩ :=
    actual_nongrowing_four_relation t L 4 9 15 12 d (by omega) hd hp hmode
  have hs := four_nine_fifteen_twelve_nongrowing_source _ hno
  have hmode2 : ∀ q J, Admissible J q → 4 ≤ J →
      wordPrefix (nextColumns q J) 4 = [2,4,17,15] →
      DecimalDigits.carry q J = 0 := by
    intro q J ha hJ hprefix
    exact short_forward_nongrowing 2 [4,17,15] (by decide) (by decide)
      (two_four_seventeen_growing_impossible 15) q J ha
      (by change 4 ≤ J; omega) hprefix
  obtain ⟨f,H,hf,hHK,hw2,hcols2,ho2,hno2⟩ :=
    actual_nongrowing_four_relation (t-1) K 2 4 17 15 e
      (by omega) he hs hmode2
  have hs2 := two_four_seventeen_fifteen_nongrowing_source _ hno2
  have hnext := actual_one_two_eight_seventeen_earlier_history
    ((t-1)-1) H f (by omega) hf hs2
  exact ⟨e,K,f,H,⟨he,hKL,hw,hcols,ho,hp,hs,hno⟩,
    ⟨hf,hHK,hw2,hcols2,ho2,hs,hs2,hno2⟩,by omega,hnext⟩

def NineNineElevenBZeroEarlierHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K b, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧ 7 ≤ K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    wordPrefix (columnSum e K) 4 = [4,9+5*b,15,12-10*b] ∧
    NineNineElevenNongrowingPorts (columnSum e K) K b 0 ∧
    DecimalDigits.carry (columnSum e K) 4 = 1-b ∧
    NoOverflow [9,9,11,5] (wordPrefix (columnSum e K) 4) 0 0 ∧
    (b = 0 → FourNineTwelveEarlierHistory (t-1) K e)

theorem nine_nine_eleven_refine_same_bzero_history
    (t L : Nat) (d : Nat → Nat)
    (history : NineNineElevenFiveHistory t L d) :
    NineNineElevenBZeroEarlierHistory t L d := by
  obtain ⟨e,K,b,he,hKL,hK,hw,hcols,ho,hp,hports,hc4,hno⟩ := history
  have hnew : b = 0 → FourNineTwelveEarlierHistory (t-1) K e := by
    intro hbzero
    exact actual_four_nine_fifteen_twelve_earlier_history (t-1) K e
      (by omega) he (by simpa [hbzero] using hp)
  exact ⟨e,K,b,he,hKL,hK,hw,hcols,ho,hp,hports,hc4,hno,hnew⟩

theorem nine_nine_eleven_bzero_history_preserves_parent
    (t L : Nat) (d : Nat → Nat)
    (history : NineNineElevenBZeroEarlierHistory t L d) :
    NineNineElevenFiveHistory t L d := by
  obtain ⟨e,K,b,he,hKL,hK,hw,hcols,ho,hp,hports,hc4,hno,_hnew⟩ := history
  exact ⟨e,K,b,he,hKL,hK,hw,hcols,ho,hp,hports,hc4,hno⟩

#print axioms actual_three_ten_small_impossible
#print axioms actual_seven_zero_bit_impossible
#print axioms actual_fourteen_zero_three_plus_impossible
#print axioms actual_seven_four_sixteen_impossible
#print axioms actual_fourteen_nine_twelve_impossible
#print axioms five_five_three_growing_prefix
#print axioms actual_five_five_three_nongrowing_predecessor
#print axioms actual_one_six_five_high_impossible
#print axioms actual_two_twelve_eleven_even_impossible
#print axioms actual_five_five_three_fourteen_impossible
#print axioms actual_five_five_three_nine_earlier_history
#print axioms five_five_three_nine_history_preserves_first_step
#print axioms actual_ten_ten_seven_nine_earlier_history
#print axioms actual_one_two_eight_seventeen_earlier_history
#print axioms actual_four_nine_fifteen_twelve_earlier_history
#print axioms nine_nine_eleven_refine_same_bzero_history
#print axioms nine_nine_eleven_bzero_history_preserves_parent

end Actual196TwoFourteenPZeroAOne
