import P196.Actual196FiveFamilyFinalFBalances

/-!
A fifth-column obstruction for the retained R arm with original u=v=w=0.
The two SAME nongrowing predecessors force a fifth coefficient at least14,
while the growing predecessor of their last row emits at most12 there.
The competing nongrowing mode ends at the accepted head-one large obstruction.
All ages are derived from the actual canonical witnesses; the input needs only
width at least6. The bit-one fourth arm and all other R arms remain.
Source-only preparation. Native compilation and independent peer are pending.
-/
namespace Actual196FourteenSevenEightLowFourthObstruction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FiveFamilyFinalF

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- The first three exact inverse frames are reused from the accepted
EFamilyRestriction83d07316 fourth-zero proof, with zero duplicate helper credit. -/
private theorem ng_fourteen_seven_eight_low_fourth
    (c Y : Nat) (hc : c < 2) (src : List Nat)
    (h : NoOverflow [14,7,8,2+4*c,Y] src 0 0) :
    ∃ Z, src = [7,3,14,2*c,Z] ∧ 9 ≤ Z := by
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
    nongrowing_inverse_unique (8) a2 (0) (1) z2
      (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 14 := by simpa using heq2
  have hz2eq : z2 = 0 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_s4,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 2*c ∧ z3 = 1 := by
    have hcases : c = 0 ∨ c = 1 := by omega
    rcases hcases with rfl | rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,
        SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 ⊢ <;> omega
  have hl3 : SevenColumn.carry a3 1 = 0 := by
    rw [h3.1]
    simp only [SevenColumn.carry]
    omega
  rw [hl3,h3.2] at tail3
  obtain ⟨Z,n,_s5,hs4,_hZ,hn,hy4,_hv4,tail4⟩ := nongrowing_uncons tail3
  have hlarge : 9 ≤ Z := by
    have hreverse : (Z+n)/10 = 1 := hy4
    omega
  cases tail4
  refine ⟨Z,?_,hlarge⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0,h1,h2,h3.1]

private theorem ng_seven_three_fourteen_low_fourth
    (c Z : Nat) (hc : c < 2) (hZ : 9 ≤ Z) (src : List Nat)
    (h : NoOverflow [7,3,14,2*c,Z] src 0 0) :
    ∃ V, src = [3,11,16,9+c,V] ∧ 14 ≤ V := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique
    7 a0 0 0 z0 (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 3 := by simpa using heq0
  have hz0eq : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique
    3 a1 0 1 z1 (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 11 := by simpa using heq1
  have hz1eq : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a2,z2,_r2,hs2,ha2,hz2,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨heq2,hport2,hlow2⟩ := nongrowing_inverse_unique
    14 a2 1 1 z2 (by decide) (by decide) (by decide) ha2 (by decide) hz2 hy2 hv2
  have h2 : a2 = 16 := by simpa using heq2
  have hz2eq : z2 = 1 := by simpa using hport2
  rw [hlow2,hz2eq] at tail2
  obtain ⟨a3,z3,_r3,hs3,ha3,hz3,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  have h3 : a3 = 9+c ∧ z3 = 1 := by
    have hcases : c = 0 ∨ c = 1 := by omega
    rcases hcases with rfl | rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,
        SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 ⊢ <;> omega
  have hl3 : SevenColumn.carry a3 1 = 1 := by
    rw [h3.1]
    simp only [SevenColumn.carry]
    omega
  rw [hl3,h3.2] at tail3
  obtain ⟨V,n,_r4,hs4,hV,hn,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hlarge : 14 ≤ V := by
    have hreverse : (V+n)/10 = 1 := hy4
    have hvalue : Z = (V+1)%10 + (V+n)%10 := hv4
    have hV9 : 9 ≤ V := by omega
    have hVne : V ≠ 9 := by
      intro heq
      have hn1 : n = 1 := by omega
      rw [heq,hn1] at hvalue
      omega
    have hV10 : 10 ≤ V := by omega
    have hmod1 : (V+1)%10 = V-9 := by omega
    have hmodn : (V+n)%10 = V+n-10 := by omega
    rw [hmod1,hmodn] at hvalue
    omega
  cases tail4
  refine ⟨V,?_,hlarge⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0,h1,h2,h3.1]

private theorem growing_three_eleven_sixteen_low_high_impossible
    (c V : Nat) (hc : c < 2) (hV : 14 ≤ V) (src : List Nat)
    (h : OverflowTail [11,16,9+c,V] src 12 1 1) : False := by
  obtain ⟨a,u,_s1,_hs1,ha,hu,hy1,hv1,tail1⟩ := overflow_uncons h
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨haeq,hlowa⟩ := growing_source_balance 3 8 1 a u r1
    (by decide) (by decide) (by decide) ha hu hr1 hy1 hv1 hrev1
  rw [hlowa,haeq] at tail1
  obtain ⟨b,v,_s2,_hs2,hb,hv,hy2,hval2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  obtain ⟨hbeq,hlowb⟩ := growing_source_balance 8 8 u b v r2
    (by decide) (by decide) hu hb hv hr2 hy2 hval2 hrev2
  rw [hlowb,hbeq] at tail2
  obtain ⟨C,w,_s3,_hs3,hC,hw,hy3,hval3,tail3⟩ := overflow_uncons tail2
  obtain ⟨r3,hr3,hrev3⟩ := tail3.outer_carry
  have hvalue : 8+(1+c) = lowDigit C v + lowDigit (8+9*v) w := by omega
  obtain ⟨hCeq,hlowC⟩ := growing_source_balance 8 (1+c) v C w r3
    (by omega) (by omega) hv hC hw hr3 hy3 hvalue hrev3
  rw [hlowC,hCeq] at tail3
  obtain ⟨D,y,_s4,_hs4,_hD,hy,hy4,hval4,_tail4⟩ := overflow_uncons tail3
  have hbound := (growing_output_bounds (1+c) w V D y hw hy hy4 hval4).2
  omega

private theorem ng_three_eleven_sixteen_first_two
    (c V : Nat) (src : List Nat)
    (h : NoOverflow [3,11,16,9+c,V] src 0 0) :
    ∃ a b e, src = [1,15,a,b,e] := by
  obtain ⟨a0,z0,_r0,hs0,ha0,hz0,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨heq0,hport0,hlow0⟩ := nongrowing_inverse_unique
    3 a0 0 0 z0 (by decide) (by decide) (by decide) ha0 (by decide) hz0 hy0 hv0
  have h0 : a0 = 1 := by simpa using heq0
  have hz0eq : z0 = 1 := by simpa using hport0
  rw [hlow0,hz0eq] at tail0
  obtain ⟨a1,z1,_r1,hs1,ha1,hz1,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨heq1,hport1,hlow1⟩ := nongrowing_inverse_unique
    11 a1 0 1 z1 (by decide) (by decide) (by decide) ha1 (by decide) hz1 hy1 hv1
  have h1 : a1 = 15 := by simpa using heq1
  have hz1eq : z1 = 1 := by simpa using hport1
  rw [hlow1,hz1eq] at tail1
  obtain ⟨a,_z2,_r2,hs2,_ha2,_hz2,_hy2,_hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨b,_z3,_r3,hs3,_ha3,_hz3,_hy3,_hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨e,_z4,_r4,hs4,_ha4,_hz4,_hy4,_hv4,tail4⟩ := nongrowing_uncons tail3
  cases tail4
  exact ⟨a,b,e,by rw [hs0,hs1,hs2,hs3,hs4,h0,h1]⟩

/-- The second coefficient3 is below the growing output bound from source16.
This adapts only the unused tail of the accepted E-family private helper. -/
private theorem growing_seven_three_fourteen_impossible
    (c Z : Nat) (src : List Nat)
    (h : OverflowTail [3,14,2*c,Z] src 16 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
  simp only [SevenColumn.lowDigit] at hv
  omega

theorem actual_three_eleven_sixteen_low_high_impossible
    (t L c V : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hc : c < 2) (hV : 14 ≤ V)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [3,11,16,9+c,V]) : False := by
  have hmode : ∀ q K, Admissible K q → 5 ≤ K →
      wordPrefix (nextColumns q K) 5 = [3,11,16,9+c,V] →
      DecimalDigits.carry q K = 0 := by
    intro q K ha hK hip
    exact short_forward_nongrowing 3 [11,16,9+c,V] (by decide) (by decide)
      (growing_three_eleven_sixteen_low_high_impossible c V hc hV) q K ha
      (by change 5 ≤ K; exact hK) hip
  obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
    actual_nongrowing_five_relation t L 3 11 16 (9+c) V d hL hd hp hmode
  obtain ⟨a,b,f,hs⟩ := ng_three_eleven_sixteen_first_two c V _ hno
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hs
  change columnSum e K 0 = 1 at h0
  change columnSum e K 1 = 15 at h1
  have ht := actual_width_four_positive (t-1) K e (by omega) he
  exact Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
    (t-1) K e ht (by omega) he h0 (by omega)

theorem actual_fourteen_seven_eight_low_fourth_impossible
    (t L c : Nat) (d : Nat → Nat) (hL : 6 ≤ L) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,7,8,2+4*c]) : False := by
  have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hp
  have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hp
  have h2 := congrArg (fun xs : List Nat => xs.getD 2 0) hp
  have h3 := congrArg (fun xs : List Nat => xs.getD 3 0) hp
  change columnSum d L 0 = 14 at h0
  change columnSum d L 1 = 7 at h1
  change columnSum d L 2 = 8 at h2
  change columnSum d L 3 = 2+4*c at h3
  have hp5 : wordPrefix (columnSum d L) 5 = [14,7,8,2+4*c,columnSum d L 4] := by
    rw [Actual196FiveFamilyFinalF.prefix_five,h0,h1,h2,h3]
  obtain ⟨S,KS,hS,hKS,_hwS,_hmapS,_hoS,hnoS⟩ :=
    actual_nongrowing_five_relation t L 14 7 8 (2+4*c) (columnSum d L 4)
      d hL hd hp5 (by
        intro q K ha _hK hip
        have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
        change nextColumns q K 0 = 14 at hhead
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  obtain ⟨Z,hpS,hZ⟩ := ng_fourteen_seven_eight_low_fourth c _ hc _ hnoS
  obtain ⟨T,KT,hT,hKT,_hwT,_hmapT,_hoT,hnoT⟩ :=
    actual_nongrowing_five_relation (t-1) KS 7 3 14 (2*c) Z
      S (by omega) hS hpS (by
        intro q K ha hK hip
        exact short_forward_nongrowing 7 [3,14,2*c,Z] (by decide) (by decide)
          (growing_seven_three_fourteen_impossible c Z) q K ha
          (by change 5 ≤ K; exact hK) hip)
  obtain ⟨V,hpT,hV⟩ := ng_seven_three_fourteen_low_fourth c Z hc hZ _ hnoT
  exact actual_three_eleven_sixteen_low_high_impossible
    ((t-1)-1) KT c V T (by omega) hc hV hT hpT

/-- The original fourth bit is retained and forced to1 on this SAME actual row. -/
theorem actual_fourteen_seven_eight_fourth_bit_one
    (t L c w : Nat) (d : Nat → Nat) (hL : 6 ≤ L)
    (hc : c < 2) (hw : w < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [14,7,8,2+4*c+9*w]) :
    w = 1 := by
  by_cases hw1 : w = 1
  · exact hw1
  · have hw0 : w = 0 := by omega
    have hp0 : wordPrefix (columnSum d L) 4 = [14,7,8,2+4*c] := by
      simpa only [hw0,Nat.mul_zero,Nat.add_zero] using hp
    exact False.elim
      (actual_fourteen_seven_eight_low_fourth_impossible t L c d hL hc hd hp0)

end Actual196FourteenSevenEightLowFourthObstruction

#print axioms Actual196FourteenSevenEightLowFourthObstruction.actual_three_eleven_sixteen_low_high_impossible
#print axioms Actual196FourteenSevenEightLowFourthObstruction.actual_fourteen_seven_eight_low_fourth_impossible
#print axioms Actual196FourteenSevenEightLowFourthObstruction.actual_fourteen_seven_eight_fourth_bit_one
