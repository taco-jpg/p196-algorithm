import P196.Actual196TwoFourteenPZeroAOneTenNineOne

/-!
Restriction of the SAME actual [9,9,11,5+9*z] predecessor supplied by TenNineOne.
The original terminal bit is forced to zero. The canonical predecessor, its full
column map, both second-nine alternatives, and every actual carry port survive.
Minimal old FirstBit and RemainingHistory proofs are recovered privately with
exact attribution. They are not new mathematical discoveries. The stopped
provisional duplicate is preserved separately and was never run through Lean.
Current source remains native/source-peer pending until its exact gate closes.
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

-- Compatibility adapter to the compiled exceptional-nine interface.
-- EighteenModes.nine_upper_one_boundary supplies all these cases.
private theorem nine_zero_one_sources
    (a z : Nat) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : 9 = lowDigit a 0 + lowDigit a z) :
    (a = 9 ∧ z = 1 ∧ SevenColumn.carry a 0 = 0) ∨
    (a = 14 ∧ z = 1 ∧ SevenColumn.carry a 0 = 1) := by
  obtain ⟨b,hb,heq,hz1,hc⟩ :=
    Actual196FourteenSourceEighteenModes.nine_upper_one_boundary a z ha hz hy hv
  have hbit : b = 0 ∨ b = 1 := by omega
  rcases hbit with rfl | rfl
  · exact Or.inl ⟨by simpa using heq,hz1,by simpa using hc⟩
  · exact Or.inr ⟨by simpa using heq,hz1,by simpa using hc⟩

/-- Reused declaration nine_nine_large_growing_impossible; defining source e0b3e66236588c5f43eb5f8706b3610829fc2195.
Attributed recovery only; no new mathematical credit for this declaration. -/
private theorem nine_nine_large_growing_impossible
    (v : Nat) (hvlarge : 11 ≤ v) (s : List Nat)
    (h : OverflowTail [9,v] s 18 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  obtain ⟨heq,hlow⟩ := growing_zero_balance 9 1 a z w
    (by decide) ha hz hw hy hv hy2
  rw [hlow,heq] at hv2
  rw [heq] at hy2
  have hbound := growing_output_bounds 0 z v b w hz hw hy2 hv2
  omega

/-- Reused declaration forward_nine_nine_large_nongrowing; defining source e0b3e66236588c5f43eb5f8706b3610829fc2195.
Attributed recovery only; no new mathematical credit for this declaration. -/
private theorem forward_nine_nine_large_nongrowing
    (q : Nat → Nat) (K v : Nat)
    (ha : Admissible K q) (hK : 3 ≤ K) (hv : 11 ≤ v)
    (hp : wordPrefix (nextColumns q K) 3 = [9,9,v]) :
    DecimalDigits.carry q K = 0 := by
  exact short_forward_nongrowing 9 [9,v] (by decide) (by decide)
    (nine_nine_large_growing_impossible v hv) q K ha (by change 3 ≤ K; omega) hp

/-- Reused declaration actual_nine_nine_large_nongrowing_predecessor; defining source e0b3e66236588c5f43eb5f8706b3610829fc2195.
Attributed recovery only; no new mathematical credit for this declaration. -/
private theorem actual_nine_nine_large_nongrowing_predecessor
    (t L v : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L) (hv : 11 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [9,9,v]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d ht hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho := forward_nine_nine_large_nongrowing q K v ha (by omega) hv hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho⟩

/-- Reused declaration nine_nine_eleven_nongrowing_prefix; defining source e0b3e66236588c5f43eb5f8706b3610829fc2195.
Attributed recovery only; no new mathematical credit for this declaration. -/
private theorem nine_nine_eleven_nongrowing_prefix
    (s : List Nat) (h : NoOverflow [9,9,11] s 0 0) :
    s = [4,9,15] ∨ s = [4,14,15] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨h0,hzport0,hlow0⟩ := nine_zero_ports a0 z0 ha0 hz0 hy0 hv0
  rw [hlow0,hzport0] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  rcases nine_zero_one_sources a1 z1 ha1 hz1 hy1 hv1 with hsmall | hlarge
  · obtain ⟨h1,hzport1,hlow1⟩ := hsmall
    rw [hlow1,hzport1] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,_hzport2,_hlow2⟩ := nongrowing_inverse_unique 11 a2 0 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
    have h2 : a2 = 15 := by simpa using heq2
    cases tail2
    left
    rw [hs0,hs1,hs2,h0,h1,h2]
  · obtain ⟨h1,hzport1,hlow1⟩ := hlarge
    rw [hlow1,hzport1] at tail1
    obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
    obtain ⟨heq2,_hzport2,_hlow2⟩ := nongrowing_inverse_unique 11 a2 1 1 z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
    have h2 : a2 = 15 := by simpa using heq2
    cases tail2
    right
    rw [hs0,hs1,hs2,h0,h1,h2]

/-- Reused declaration NineNineElevenNongrowingPorts; defining source e0b3e66236588c5f43eb5f8706b3610829fc2195.
Attributed recovery only; no new mathematical credit for this declaration. -/
def NineNineElevenNongrowingPorts (q : Nat → Nat) (K b p : Nat) : Prop :=
  b < 2 ∧ p < 2 ∧
    b = DecimalDigits.carry q 2 ∧ p = DecimalDigits.carry q (K-4) ∧
    DecimalDigits.carry q 1 = 0 ∧ DecimalDigits.carry q 3 = 1 ∧
    DecimalDigits.carry q (K-1) = 1 ∧
    DecimalDigits.carry q (K-2) = 1 ∧
    DecimalDigits.carry q (K-3) = 1-b ∧
    SevenColumn.carry (q 3) p = 1-b

/-- Reused declaration nine_nine_eleven_forward_nongrowing_prefix_ports; defining source e0b3e66236588c5f43eb5f8706b3610829fc2195.
Attributed recovery only; no new mathematical credit for this declaration. -/
private theorem nine_nine_eleven_forward_nongrowing_prefix_ports
    (q : Nat → Nat) (K u : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [9,9,11,u]) :
    ∃ b p, NineNineElevenNongrowingPorts q K b p ∧
      wordPrefix q 3 = [4,9+5*b,15] ∧ q 3 < 19 ∧
      u = lowDigit (q 3) 1 + lowDigit (q 3) p := by
  have hp3 := congrArg (List.take 3) hp
  change wordPrefix (nextColumns q K) 3 = [9,9,11] at hp3
  have hno := nongrowing_prefix q K 3 [9,9,11] ha (by omega) ho hp3
  have hchoice : ∃ b, b < 2 ∧ wordPrefix q 3 = [4,9+5*b,15] := by
    rcases nine_nine_eleven_nongrowing_prefix _ hno with hs | hs
    · exact ⟨0,by decide,by simpa using hs⟩
    · exact ⟨1,by decide,by simpa using hs⟩
  obtain ⟨b,hb,hprefix⟩ := hchoice
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hprefix
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hprefix
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hprefix
  change q 0 = 4 at h0
  change q 1 = 9+5*b at h1
  change q 2 = 15 at h2
  have he0 := congrArg (fun s : List Nat => s.getD 0 0) hp
  have he1 := congrArg (fun s : List Nat => s.getD 1 0) hp
  have he2 := congrArg (fun s : List Nat => s.getD 2 0) hp
  have he3 := congrArg (fun s : List Nat => s.getD 3 0) hp
  change nextColumns q K 0 = 9 at he0
  change nextColumns q K 1 = 9 at he1
  change nextColumns q K 2 = 11 at he2
  change nextColumns q K 3 = u at he3
  have hb' : b = 0 ∨ b = 1 := by omega
  have hc1 : DecimalDigits.carry q 1 = 0 := by
    change (q 0+0)/10 = 0
    rw [h0]
  have hc2 : DecimalDigits.carry q 2 = b := by
    change (q 1+DecimalDigits.carry q 1)/10 = b
    rw [h1,hc1]
    rcases hb' with rfl | rfl <;> decide
  have hc3 : DecimalDigits.carry q 3 = 1 := by
    change (q 2+DecimalDigits.carry q 2)/10 = 1
    rw [h2,hc2]
    rcases hb' with rfl | rfl <;> decide
  have hr1bound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-1) (by omega)
  have hr2bound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-2) (by omega)
  have hr3bound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-3) (by omega)
  have em0 := folded_emission_no_overflow q K 0 (by omega) ha.2.2.2.1 ho
  change nextColumns q K 0 =
    (q 0+0)%10 + (q 0+DecimalDigits.carry q (K-1))%10 at em0
  rw [he0,h0] at em0
  have hr1 : DecimalDigits.carry q (K-1) = 1 := by
    have hbit : DecimalDigits.carry q (K-1) = 0 ∨
        DecimalDigits.carry q (K-1) = 1 := by omega
    rcases hbit with hz | hone
    · rw [hz] at em0
      omega
    · exact hone
  have hi1 : K-1-1 = K-2 := by omega
  have hi2 : K-1-2 = K-3 := by omega
  have hi3 : K-1-3 = K-4 := by omega
  have em1 := folded_emission_no_overflow q K 1 (by omega) ha.2.2.2.1 ho
  rw [hi1,he1,h1,hc1] at em1
  have hr2 : DecimalDigits.carry q (K-2) = 1 := by
    have hbit : DecimalDigits.carry q (K-2) = 0 ∨
        DecimalDigits.carry q (K-2) = 1 := by omega
    rcases hbit with hz | hone
    · rcases hb' with hbzero | hbone
      · simp only [hz,hbzero] at em1
        omega
      · simp only [hz,hbone] at em1
        omega
    · exact hone
  have em2 := folded_emission_no_overflow q K 2 (by omega) ha.2.2.2.1 ho
  rw [hi2,he2,h2,hc2] at em2
  have hr3 : DecimalDigits.carry q (K-3) = 1-b := by
    have hbit : DecimalDigits.carry q (K-3) = 0 ∨
        DecimalDigits.carry q (K-3) = 1 := by omega
    rcases hb' with hbzero | hbone <;> rcases hbit with hz | hone
    · simp only [hbzero,hz] at em2 ⊢
      omega
    · simp only [hbzero,hone] at em2 ⊢
    · simp only [hbone,hz] at em2 ⊢
    · simp only [hbone,hone] at em2 ⊢
      omega
  let p := DecimalDigits.carry q (K-4)
  have hpbit : p < 2 := by
    have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 (K-4) (by omega)
    change DecimalDigits.carry q (K-4) < 2
    omega
  have ht := (folded_carry_transition q K 3 (by omega) ha.2.2.2.1).2
  rw [hi3,hr3] at ht
  have hy : SevenColumn.carry (q 3) p = 1-b := by
    change (q 3+DecimalDigits.carry q (K-4))/10 = 1-b
    exact ht.symm
  have em3 := folded_emission_no_overflow q K 3 (by omega) ha.2.2.2.1 ho
  have hu : u = lowDigit (q 3) 1 + lowDigit (q 3) p := by
    change u = (q 3+1)%10 + (q 3+DecimalDigits.carry q (K-4))%10
    simpa only [hi3,he3,hc3] using em3
  have hq3 : q 3 < 19 := by
    have hbound := ha.2.2.1 3 (by omega)
    omega
  exact ⟨b,p,⟨hb,hpbit,hc2.symm,rfl,hc1,hc3,hr1,hr2,hr3,hy⟩,
    hprefix,hq3,hu⟩

/-- Reused declaration five_fifteen_source_boundary; defining source 781a805c68160c07b91dbcbea9cdb1c102711818.
Attributed recovery only; no new mathematical credit for this declaration. -/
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

/-- Reused declaration thirteen_one_one_source_lower; defining source 781a805c68160c07b91dbcbea9cdb1c102711818.
Attributed recovery only; no new mathematical credit for this declaration. -/
private theorem thirteen_one_one_source_lower
    (v a z : Nat) (hvlarge : 13 ≤ v) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : v = lowDigit a 1 + lowDigit a z) : 16 ≤ a := by
  have hz' : z = 0 ∨ z = 1 := by omega
  have hm0 := Nat.mod_add_div a 10
  have hm1 := Nat.mod_add_div (a+1) 10
  rcases hz' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

/-- Reused declaration sixteen_zero_one_source_eighteen; defining source 781a805c68160c07b91dbcbea9cdb1c102711818.
Attributed recovery only; no new mathematical credit for this declaration. -/
private theorem sixteen_zero_one_source_eighteen
    (v a z : Nat) (hvlarge : 16 ≤ v) (ha : a < 19) (hz : z < 2)
    (hy : SevenColumn.carry a z = 1)
    (hv : v = lowDigit a 0 + lowDigit a z) : a = 18 := by
  have hz' : z = 0 ∨ z = 1 := by omega
  have hm0 := Nat.mod_add_div a 10
  have hm1 := Nat.mod_add_div (a+1) 10
  rcases hz' with rfl | rfl <;>
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at * <;> omega

/-- Reused declaration one_two_eight_eighteen_growing_impossible; defining source 781a805c68160c07b91dbcbea9cdb1c102711818.
Attributed recovery only; no new mathematical credit for this declaration. -/
private theorem one_two_eight_eighteen_growing_impossible
    (s : List Nat) (h : OverflowTail [2,8,18] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail
  obtain ⟨c,r,_s3,_hs3,_hc,hr,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 1 1 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow1,heq1] at hv2
  rw [heq1] at hy2
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 1 7 z b w r
    (by decide) (by decide) hz hb hw hr hy2 hv2 hy3
  rw [hlow1,hlow2,heq2] at hv3
  rw [heq2] at hy3
  have hbound := growing_output_bounds 7 w 18 c r hw hr hy3 hv3
  omega

/-- Reused declaration two_four_seventeen_growing_impossible; defining source 781a805c68160c07b91dbcbea9cdb1c102711818.
Attributed recovery only; no new mathematical credit for this declaration. -/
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

/-- Reused declaration four_nine_fifteen_large_growing_impossible; defining source 781a805c68160c07b91dbcbea9cdb1c102711818.
Attributed recovery only; no new mathematical credit for this declaration. -/
private theorem four_nine_fifteen_large_growing_impossible
    (u : Nat) (hu : 13 ≤ u) (s : List Nat)
    (h : OverflowTail [9,15,u] s 13 1 1) : False := by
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

/-- Reused declaration two_four_seventeen_large_nongrowing_source; defining source 781a805c68160c07b91dbcbea9cdb1c102711818.
Attributed recovery only; no new mathematical credit for this declaration. -/
private theorem two_four_seventeen_large_nongrowing_source
    (v : Nat) (hvlarge : 16 ≤ v) (s : List Nat)
    (h : NoOverflow [2,4,17,v] s 0 0) :
    s = [1,2,8,18] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 4 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 2 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 17 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 8 := by simpa using heq2
  have hz2eq : z2 = 1 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 := sixteen_zero_one_source_eighteen v a3 z3 hvlarge ha3 hz3 hy3 hv3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

/-- Reused declaration four_nine_fifteen_large_nongrowing_source; defining source 781a805c68160c07b91dbcbea9cdb1c102711818.
Attributed recovery only; no new mathematical credit for this declaration. -/
private theorem four_nine_fifteen_large_nongrowing_source
    (u : Nat) (hu : 13 ≤ u) (s : List Nat)
    (h : NoOverflow [4,9,15,u] s 0 0) :
    ∃ v, 16 ≤ v ∧ s = [2,4,17,v] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨h1,hport1,hlow1⟩ := nine_zero_ports a1 z1 ha1 hz1 hy1 hv1
  rw [hlow1,hport1] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 15 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 17 := by simpa using heq2
  have hz2eq : z2 = 1 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 := thirteen_one_one_source_lower u a3 z3 hu ha3 hz3 hy3 hv3
  cases tail3
  refine ⟨a3,h3,?_⟩
  rw [hs0,hs1,hs2,hs3,h0,h1,h2]

/-- Reused declaration actual_one_two_eight_eighteen_impossible; defining source 781a805c68160c07b91dbcbea9cdb1c102711818.
Attributed recovery only; no new mathematical credit for this declaration. -/
private theorem actual_one_two_eight_eighteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [1,2,8,18]) : False := by
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hz := short_forward_nongrowing 1 [2,8,18] (by decide) (by decide)
    one_two_eight_eighteen_growing_impossible q K ha (by change 4 ≤ K; omega) hip
  omega

/-- Reused declaration actual_two_four_seventeen_large_impossible; defining source 781a805c68160c07b91dbcbea9cdb1c102711818.
Attributed recovery only; no new mathematical credit for this declaration. -/
private theorem actual_two_four_seventeen_large_impossible
    (t L v : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 5 ≤ L) (hvlarge : 16 ≤ v)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,4,17,v]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 2 [4,17,v] (by decide) (by decide)
    (two_four_seventeen_growing_impossible v) q K ha (by change 4 ≤ K; omega) hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [2,4,17,v] ha (by omega) ho hip
  have hsource := two_four_seventeen_large_nongrowing_source v hvlarge _ hno
  exact actual_one_two_eight_eighteen_impossible (t-1) K e
    (by omega) (by omega) he hsource

/-- Reused declaration actual_four_nine_fifteen_large_impossible; defining source 781a805c68160c07b91dbcbea9cdb1c102711818.
Attributed recovery only; no new mathematical credit for this declaration. -/
private theorem actual_four_nine_fifteen_large_impossible
    (t L u : Nat) (d : Nat → Nat)
    (ht : 3 ≤ t) (hL : 5 ≤ L) (hu : 13 ≤ u)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,9,15,u]) : False := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have ho := short_forward_nongrowing 4 [9,15,u] (by decide) (by decide)
    (four_nine_fifteen_large_growing_impossible u hu) q K ha (by change 4 ≤ K; omega) hip
  have hKeq : K = L := by simpa [nextWidth,ho] using hwidth
  have hno := nongrowing_prefix q K 4 [4,9,15,u] ha (by omega) ho hip
  obtain ⟨v,hvlarge,hsource⟩ := four_nine_fifteen_large_nongrowing_source u hu _ hno
  exact actual_two_four_seventeen_large_impossible (t-1) K v e
    (by omega) (by omega) hvlarge he hsource

/-- Reused declaration one_three_thirteen_growing_impossible; defining source 02146e376f4be3f518ff49c7a70bf566eca35f06.
Attributed recovery only; no new mathematical credit for this declaration. -/
private theorem one_three_thirteen_growing_impossible
    (s : List Nat) (h : OverflowTail [3,13] s 10 1 1) : False := by
  obtain ⟨a,z,_s1,_hs,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨r,hr,hreverse⟩ := tail.outer_carry
  obtain ⟨heq,hlow⟩ := growing_source_balance 1 2 1 a z r
    (by decide) (by decide) (by decide) ha hz hr hy hv hreverse
  rw [hlow,heq] at tail
  obtain ⟨b,w,_s2,_hs2,_hb,hw,hy2,hv2,_tail2⟩ := overflow_uncons tail
  have hbound := growing_output_bounds 2 z 13 b w hz hw hy2 hv2
  omega

/-- Reused declaration actual_one_three_thirteen_impossible; defining source 02146e376f4be3f518ff49c7a70bf566eca35f06.
Attributed recovery only; no new mathematical credit for this declaration. -/
private theorem actual_one_three_thirteen_impossible
    (t L : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [1,3,13]) : False := by
  have hhead := congrArg (fun s : List Nat => s.headD 0) hp
  change columnSum d L 0 = 1 at hhead
  obtain ⟨e,K,he,hwidth,hcols,ho⟩ :=
    actual_head_one_growing_predecessor t L d ht (by omega) hd hhead
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  change DecimalDigits.carry q K = 1 at ho
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have hzero := short_forward_nongrowing 1 [3,13] (by decide) (by decide)
    one_three_thirteen_growing_impossible q K ha (by change 3 ≤ K; omega) hip
  omega

/-- Reused declaration two_seven_seven_nongrowing_source; defining source 02146e376f4be3f518ff49c7a70bf566eca35f06.
Attributed recovery only; no new mathematical credit for this declaration. -/
private theorem two_seven_seven_nongrowing_source
    (s : List Nat) (h : NoOverflow [2,7,7] s 0 0) : s = [1,3,13] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 2 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 7 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 3 := by simpa using heq1
  have hz1eq : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,_hport2,_hlow2⟩ := nongrowing_inverse_unique 7 a2 0 1 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 13 := by simpa using heq2
  cases tail2
  rw [hs0,hs1,hs2,h0,h1,h2]

/-- Reused declaration actual_two_seven_seven_growing_predecessor; defining source 02146e376f4be3f518ff49c7a70bf566eca35f06.
Attributed recovery only; no new mathematical credit for this declaration. -/
private theorem actual_two_seven_seven_growing_predecessor
    (t L : Nat) (d : Nat → Nat)
    (ht : 2 ≤ t) (hL : 4 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 3 = [2,7,7]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 1 := by
  obtain ⟨e,K,he,hwidth,hcols⟩ :=
    ZeroGapASecondActual.previous_columns t L d (by omega) hd
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  change nextWidth q K = L at hwidth
  have hmax : nextWidth q K ≤ K+1 := by
    unfold nextWidth
    split <;> omega
  have hK : 3 ≤ K := by omega
  have hip := (image_three q K L d (by omega) hcols).trans hp
  have ho : DecimalDigits.carry q K = 1 := by
    by_cases hzero : DecimalDigits.carry q K = 0
    · have hKeq : K = L := by simpa [nextWidth,hzero] using hwidth
      have hno := nongrowing_prefix q K 3 [2,7,7] ha hK hzero hip
      have hsource := two_seven_seven_nongrowing_source _ hno
      exact False.elim (actual_one_three_thirteen_impossible
        (t-1) K e (by omega) (by omega) he hsource)
    · have hbound := DecimalDigits.carry_bounded q K ha.2.2.1 K (Nat.le_refl K)
      omega
  have hKeq : K+1 = L := by simpa [nextWidth,ho] using hwidth
  exact ⟨e,K,he,hKeq,hwidth,hcols,ho⟩


/-- Fourth five/fourteen fixes the SAME reverse port, without discarding the
source-nine alternative at the second column. -/
theorem nine_nine_eleven_five_fourth_source
    (a b z p : Nat) (ha : a < 19) (hb : b < 2) (hz : z < 2) (hp : p < 2)
    (hy : SevenColumn.carry a p = 1-b)
    (hv : 5+9*z = lowDigit a 1 + lowDigit a p) :
    a = 12-10*b+4*z ∧ p = z ∧ SevenColumn.carry a 1 = 1-b := by
  have hb' : b = 0 ∨ b = 1 := by omega
  have hz' : z = 0 ∨ z = 1 := by omega
  have hp' : p = 0 ∨ p = 1 := by omega
  have hm0 := Nat.mod_add_div a 10
  have hm1 := Nat.mod_add_div (a+1) 10
  have hvalue : a = 12-10*b+4*z := by
    rcases hb' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
      rcases hp' with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv ⊢ <;> omega
  have hport : p = z := by
    rcases hb' with rfl | rfl <;> rcases hz' with rfl | rfl <;>
      rcases hp' with rfl | rfl <;>
      simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy hv ⊢ <;>
      first | rfl | omega
  have hcarry : SevenColumn.carry a 1 = 1-b := by
    rw [hvalue]
    rcases hb' with rfl | rfl <;> rcases hz' with rfl | rfl <;> decide
  exact (fun (_ : a < 19) => ⟨hvalue,hport,hcarry⟩) ha

/-- All exported ports belong to the actual source q. -/
theorem nine_nine_eleven_five_forward_ports
    (q : Nat → Nat) (K z : Nat)
    (ha : Admissible K q) (hK : 4 ≤ K) (hz : z < 2)
    (ho : DecimalDigits.carry q K = 0)
    (hp : wordPrefix (nextColumns q K) 4 = [9,9,11,5+9*z]) :
    ∃ b, NineNineElevenNongrowingPorts q K b z ∧
      wordPrefix q 4 = [4,9+5*b,15,12-10*b+4*z] ∧
      DecimalDigits.carry q 4 = 1-b := by
  obtain ⟨b,p,hports,hprefix,hq3,hemit⟩ :=
    nine_nine_eleven_forward_nongrowing_prefix_ports q K (5+9*z) ha hK ho hp
  obtain ⟨hb,hpbit,hbc,hpc,hc1,hc3,hr1,hr2,hr3,hy⟩ := hports
  obtain ⟨h3,hpz,hlow⟩ :=
    nine_nine_eleven_five_fourth_source (q 3) b z p hq3 hb hz hpbit hy hemit
  rw [hpz] at hpbit hpc hy
  have h0 := congrArg (fun s : List Nat => s.getD 0 0) hprefix
  have h1 := congrArg (fun s : List Nat => s.getD 1 0) hprefix
  have h2 := congrArg (fun s : List Nat => s.getD 2 0) hprefix
  change q 0 = 4 at h0
  change q 1 = 9+5*b at h1
  change q 2 = 15 at h2
  have hp4 : wordPrefix q 4 = [4,9+5*b,15,12-10*b+4*z] := by
    rw [prefix_four,h0,h1,h2,h3]
  have hc4 : DecimalDigits.carry q 4 = 1-b := by
    change SevenColumn.carry (q 3) (DecimalDigits.carry q 3) = 1-b
    rw [hc3]
    exact hlow
  exact ⟨b,⟨hb,hpbit,hbc,hpc,hc1,hc3,hr1,hr2,hr3,hy⟩,hp4,hc4⟩

private theorem two_seven_seven_thirteen_growing_impossible
    (s : List Nat) (h : OverflowTail [7,7,13] s 11 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,ha,hz,hy,hv,tail⟩ := overflow_uncons h
  obtain ⟨b,w,_s2,_hs2,hb,hw,hy2,hv2,tail2⟩ := overflow_uncons tail
  obtain ⟨c,r,_s3,_hs3,_hc,hr,hy3,hv3,_tail3⟩ := overflow_uncons tail2
  obtain ⟨heq1,hlow1⟩ := growing_source_balance 2 5 1 a z w
    (by decide) (by decide) (by decide) ha hz hw hy hv hy2
  rw [hlow1,heq1] at hv2
  rw [heq1] at hy2
  obtain ⟨heq2,hlow2⟩ := growing_source_balance 5 2 z b w r
    (by decide) (by decide) hz hb hw hr hy2 hv2 hy3
  rw [hlow1,hlow2,heq2] at hv3
  rw [heq2] at hy3
  have hbound := growing_output_bounds 2 w 13 c r hw hr hy3 hv3
  omega

/-- The old forced-growing [2,7,7] mode cannot emit fourth thirteen. -/
theorem actual_two_seven_seven_thirteen_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [2,7,7,13]) : False := by
  have ht := Actual196FourteenSourceNineReturnSlice.actual_width_five_three t L d hL hd
  have hp3 := congrArg (List.take 3) hp
  change wordPrefix (columnSum d L) 3 = [2,7,7] at hp3
  obtain ⟨e,K,he,hKL,hw,hcols,ho⟩ :=
    actual_two_seven_seven_growing_predecessor t L d (by omega) (by omega) hd hp3
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d (by omega) hcols).trans hp
  have hz := short_forward_nongrowing 2 [7,7,13] (by decide) (by decide)
    two_seven_seven_thirteen_growing_impossible q K ha (by change 4 ≤ K; omega) hip
  change DecimalDigits.carry q K = 1 at ho
  omega

private theorem four_fourteen_fifteen_six_growing_impossible
    (s : List Nat) (h : OverflowTail [14,15,6] s 13 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
  have hz' : z = 0 ∨ z = 1 := by omega
  have hmod := Nat.mod_lt (a+1) (by decide : 0 < 10)
  rcases hz' with rfl | rfl <;>
    simp only [SevenColumn.lowDigit] at hv <;> omega

private theorem four_fourteen_fifteen_six_nongrowing_source
    (s : List Nat) (h : NoOverflow [4,14,15,6] s 0 0) :
    s = [2,7,7,13] := by
  obtain ⟨a0,z0,_s1,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique 4 a0 0 0 z0
    (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 2 := by simpa using heq0
  have hz0eq : z0 = 0 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_s2,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique 14 a1 0 0 z1
    (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 7 := by simpa using heq1
  have hz1eq : z1 = 0 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_s3,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique 15 a2 0 0 z2
    (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 7 := by simpa using heq2
  have hz2eq : z2 = 1 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨heq3,_hport3,_hlow3⟩ := nongrowing_inverse_unique 6 a3 0 1 z3
    (by decide) (by decide) (by decide) ha3 (by decide) hz3 hy3 hv3
  have h3 : a3 = 13 := by simpa using heq3
  cases tail3
  rw [hs0,hs1,hs2,hs3,h0,h1,h2,h3]

theorem actual_four_fourteen_fifteen_six_impossible
    (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,14,15,6]) : False := by
  have hmode : ∀ q K, Admissible K q → 4 ≤ K →
      wordPrefix (nextColumns q K) 4 = [4,14,15,6] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hprefix
    exact short_forward_nongrowing 4 [14,15,6] (by decide) (by decide)
      four_fourteen_fifteen_six_growing_impossible q K ha
      (by change 4 ≤ K; omega) hprefix
  obtain ⟨e,K,he,hKL,_hw,_hcols,_ho,hno⟩ :=
    actual_nongrowing_four_relation t L 4 14 15 6 d hL hd hp hmode
  have hs := four_fourteen_fifteen_six_nongrowing_source _ hno
  exact actual_two_seven_seven_thirteen_impossible (t-1) K e (by omega) he hs

private theorem actual_four_nine_or_fourteen_fifteen_bit_zero
    (t L b z : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hb : b < 2) (hz : z < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [4,9+5*b,15,12-10*b+4*z]) :
    z = 0 := by
  by_cases hz0 : z = 0
  · exact hz0
  · have hz1 : z = 1 := by omega
    have hbit : b = 0 ∨ b = 1 := by omega
    rcases hbit with hb0 | hb1
    · have hs : wordPrefix (columnSum d L) 4 = [4,9,15,16] := by
        simpa only [hb0,hz1] using hp
      have ht := Actual196FourteenSourceNineReturnSlice.actual_width_five_three t L d hL hd
      exact False.elim (actual_four_nine_fifteen_large_impossible t L 16 d
        ht hL (by decide) hd hs)
    · have hs : wordPrefix (columnSum d L) 4 = [4,14,15,6] := by
        simpa only [hb1,hz1] using hp
      exact False.elim (actual_four_fourteen_fifteen_six_impossible t L d hL hd hs)

/-- The source-nine and source-fourteen choices remain attached to one genuine
nongrowing predecessor, with its actual lower and reverse carry values. -/
def NineNineElevenFiveHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K b, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧ 7 ≤ K ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 0 ∧
    wordPrefix (columnSum e K) 4 = [4,9+5*b,15,12-10*b] ∧
    NineNineElevenNongrowingPorts (columnSum e K) K b 0 ∧
    DecimalDigits.carry (columnSum e K) 4 = 1-b ∧
    NoOverflow [9,9,11,5] (wordPrefix (columnSum e K) 4) 0 0

theorem actual_nine_nine_eleven_five_history
    (t L z : Nat) (d : Nat → Nat) (hL : 7 ≤ L) (hz : z < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [9,9,11,5+9*z]) :
    z = 0 ∧ NineNineElevenFiveHistory t L d := by
  have ht := actual_width_four_positive t L d (by omega) hd
  have hp3 := congrArg (List.take 3) hp
  change wordPrefix (columnSum d L) 3 = [9,9,11] at hp3
  obtain ⟨e,K,he,hKL,hw,hcols,ho⟩ :=
    actual_nine_nine_large_nongrowing_predecessor t L 11 d ht (by omega)
      (by decide) hd hp3
  let q := columnSum e K
  have ha : Admissible K q := canonical_admissible _ _ _ he
  have hip := (image_four q K L d (by omega) hcols).trans hp
  obtain ⟨b,hports,hsource,hc4⟩ :=
    nine_nine_eleven_five_forward_ports q K z ha (by omega) hz ho hip
  have hz0 := actual_four_nine_or_fourteen_fifteen_bit_zero
    (t-1) K b z e (by omega) hports.1 hz he hsource
  subst z
  have hs : wordPrefix q 4 = [4,9+5*b,15,12-10*b] := by simpa using hsource
  have hip0 : wordPrefix (nextColumns q K) 4 = [9,9,11,5] := by simpa using hip
  have hno := nongrowing_prefix q K 4 [9,9,11,5] ha (by omega) ho hip0
  exact ⟨rfl,e,K,b,he,hKL,by omega,hw,hcols,ho,hs,hports,hc4,hno⟩

theorem actual_nine_nine_eleven_fourth_bit_zero
    (t L z : Nat) (d : Nat → Nat) (hL : 7 ≤ L) (hz : z < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [9,9,11,5+9*z]) : z = 0 :=
  (actual_nine_nine_eleven_five_history t L z d hL hz hd hp).1

/-- The entire original TenNineOne record is repeated byte-for-byte in its
fields; the new z=0 and earlier history use the SAME supplied e,K,z,n. -/
def TenNineOneNineHistory
    (t L r : Nat) (d : Nat → Nat) : Prop :=
  r = 0 ∧ ∃ e K z n, Canonical (orbit 196 (t-1)) e K ∧
    K+1 = L ∧ 7 ≤ K ∧ z < 2 ∧ n < 2 ∧
    nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 1 ∧
    wordPrefix (columnSum e K) 4 = [9,9,11,5+9*z] ∧
    OverflowTail [9,1,7+9*r] (segment (columnSum e K) 1 3) 9 0 1 ∧
    SevenColumn.carry (5+9*z) 1 = z ∧
    SevenColumn.carry (5+9*z) n = z ∧
    z = 0 ∧ NineNineElevenFiveHistory (t-1) K e

theorem ten_nine_one_refine_nine_history
    (t L r : Nat) (d : Nat → Nat)
    (history : TenNineOneGrowingHistory t L r d) :
    TenNineOneNineHistory t L r d := by
  obtain ⟨hr0,e,K,z,n,he,hKL,hK,hz,hn,hw,hcols,ho,hp,htail,hlow,hterminal⟩ := history
  obtain ⟨hz0,hnew⟩ := actual_nine_nine_eleven_five_history (t-1) K z e hK hz he hp
  exact ⟨hr0,e,K,z,n,he,hKL,hK,hz,hn,hw,hcols,ho,hp,htail,hlow,hterminal,hz0,hnew⟩

theorem ten_nine_one_nine_history_preserves_parent
    (t L r : Nat) (d : Nat → Nat)
    (history : TenNineOneNineHistory t L r d) :
    TenNineOneGrowingHistory t L r d := by
  obtain ⟨hr0,e,K,z,n,he,hKL,hK,hz,hn,hw,hcols,ho,hp,htail,hlow,hterminal,_hz0,_hnew⟩ := history
  exact ⟨hr0,e,K,z,n,he,hKL,hK,hz,hn,hw,hcols,ho,hp,htail,hlow,hterminal⟩

def OneZeroElevenEightNineHistory
    (t L : Nat) (d : Nat → Nat) : Prop :=
  ∃ e K r n, Canonical (orbit 196 (t-1)) e K ∧ K+1 = L ∧ 4 ≤ K ∧
    r < 2 ∧ n < 2 ∧ nextWidth (columnSum e K) K = L ∧
    (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
    DecimalDigits.carry (columnSum e K) K = 1 ∧
    wordPrefix (columnSum e K) 4 = [10,9,1,7+9*r] ∧
    OverflowTail [0,11,8] (segment (columnSum e K) 1 3) 10 1 1 ∧
    SevenColumn.carry (7+9*r) n = r ∧
    TenNineOneNineHistory (t-1) K r e

theorem one_zero_eleven_eight_refine_nine_history
    (t L : Nat) (d : Nat → Nat)
    (history : OneZeroElevenEightRestrictedHistory t L d) :
    OneZeroElevenEightNineHistory t L d := by
  obtain ⟨e,K,r,n,he,hKL,hK,hr,hn,hw,hcols,ho,hp,htail,hterminal,hold⟩ := history
  exact ⟨e,K,r,n,he,hKL,hK,hr,hn,hw,hcols,ho,hp,htail,hterminal,
    ten_nine_one_refine_nine_history (t-1) K r e hold⟩

theorem one_zero_eleven_eight_nine_preserves_parent
    (t L : Nat) (d : Nat → Nat)
    (history : OneZeroElevenEightNineHistory t L d) :
    OneZeroElevenEightRestrictedHistory t L d := by
  obtain ⟨e,K,r,n,he,hKL,hK,hr,hn,hw,hcols,ho,hp,htail,hterminal,hnew⟩ := history
  exact ⟨e,K,r,n,he,hKL,hK,hr,hn,hw,hcols,ho,hp,htail,hterminal,
    ten_nine_one_nine_history_preserves_parent (t-1) K r e hnew⟩

#print axioms nine_nine_eleven_five_fourth_source
#print axioms nine_nine_eleven_five_forward_ports
#print axioms actual_two_seven_seven_thirteen_impossible
#print axioms actual_four_fourteen_fifteen_six_impossible
#print axioms actual_nine_nine_eleven_five_history
#print axioms actual_nine_nine_eleven_fourth_bit_zero
#print axioms ten_nine_one_refine_nine_history
#print axioms ten_nine_one_nine_history_preserves_parent
#print axioms one_zero_eleven_eight_refine_nine_history
#print axioms one_zero_eleven_eight_nine_preserves_parent

end Actual196TwoFourteenPZeroAOne
