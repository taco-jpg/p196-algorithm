import P196.Actual196FiveFamilyFinalFBalances

/-!
The retained original fourth-bit-one R row has two SAME nongrowing predecessors.
The actual incoming mode of the last row bounds its fifth coefficient below.
The coupled original Q fifth equation then retains exactly three assignments,
without identifying its original terminal bit with a later inverse carry.
Source-only preparation; native compilation and independent peer are pending.
-/
namespace Actual196FourteenSevenEightHighFourthRestriction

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

/-- The first three inverse frames retain their exact attributed E-family proof. -/
private theorem ng_fourteen_seven_eight_high_fourth
    (c Y : Nat) (hc : c < 2) (src : List Nat)
    (h : NoOverflow [14,7,8,11+4*c,Y] src 0 0) :
    ∃ Z n, n < 2 ∧ src = [7,3,14,5+2*c,Z] ∧
      SevenColumn.carry Z n = 0 ∧
      Y = lowDigit Z 0 + lowDigit Z n ∧ Z ≤ 9 := by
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
  have h3 : a3 = 5+2*c ∧ z3 = 0 := by
    have hcases : c = 0 ∨ c = 1 := by omega
    rcases hcases with rfl | rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,
        SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 ⊢ <;> omega
  have hl3 : SevenColumn.carry a3 1 = 0 := by
    rw [h3.1]
    simp only [SevenColumn.carry]
    omega
  rw [hl3,h3.2] at tail3
  obtain ⟨Z,n,_s5,hs4,_hZ,hn,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hsmall : Z ≤ 9 := by
    have hreverse : (Z+n)/10 = 0 := hy4
    omega
  cases tail4
  refine ⟨Z,n,hn,?_,hy4,hv4,hsmall⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0,h1,h2,h3.1]

private theorem ng_seven_three_fourteen_high_fourth
    (c Z : Nat) (hc : c < 2) (src : List Nat)
    (h : NoOverflow [7,3,14,5+2*c,Z] src 0 0) :
    ∃ V n, n < 2 ∧ src = [3,11,16,12+c,V] ∧
      SevenColumn.carry V n = 0 ∧
      Z = lowDigit V 1 + lowDigit V n ∧ V ≤ 9 := by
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
  have h3 : a3 = 12+c ∧ z3 = 0 := by
    have hcases : c = 0 ∨ c = 1 := by omega
    rcases hcases with rfl | rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,
        SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3 ⊢ <;> omega
  have hl3 : SevenColumn.carry a3 1 = 1 := by
    rw [h3.1]
    simp only [SevenColumn.carry]
    omega
  rw [hl3,h3.2] at tail3
  obtain ⟨V,n,_r4,hs4,_hV,hn,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  have hsmall : V ≤ 9 := by
    have hreverse : (V+n)/10 = 0 := hy4
    omega
  cases tail4
  refine ⟨V,n,hn,?_,hy4,hv4,hsmall⟩
  rw [hs0,hs1,hs2,hs3,hs4,h0,h1,h2,h3.1]

private theorem growing_three_eleven_sixteen_twelve_plus_lower
    (c V : Nat) (hc : c < 2) (src : List Nat)
    (h : OverflowTail [11,16,12+c,V] src 12 1 1) : 3+c ≤ V := by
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
  have hvalue : 8+(4+c) = lowDigit C v + lowDigit (8+9*v) w := by omega
  obtain ⟨hCeq,hlowC⟩ := growing_source_balance 8 (4+c) v C w r3
    (by omega) (by omega) hv hC hw hr3 hy3 hvalue hrev3
  rw [hlowC,hCeq] at tail3
  obtain ⟨D,y,_s4,_hs4,_hD,hy,hy4,hval4,_tail4⟩ := overflow_uncons tail3
  have hbound := (growing_output_bounds (4+c) w V D y hw hy hy4 hval4).1
  omega

private theorem ng_three_eleven_sixteen_high_first_two
    (c V : Nat) (src : List Nat)
    (h : NoOverflow [3,11,16,12+c,V] src 0 0) :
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

private theorem growing_seven_three_fourteen_high_impossible
    (c Z : Nat) (src : List Nat)
    (h : OverflowTail [3,14,5+2*c,Z] src 16 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
  simp only [SevenColumn.lowDigit] at hv
  omega

theorem actual_three_eleven_sixteen_twelve_plus_fifth_lower
    (t L c V : Nat) (d : Nat → Nat)
    (hL : 6 ≤ L) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [3,11,16,12+c,V]) :
    3+c ≤ V := by
  by_cases hlarge : 3+c ≤ V
  · exact hlarge
  · have hmode : ∀ q K, Admissible K q → 5 ≤ K →
        wordPrefix (nextColumns q K) 5 = [3,11,16,12+c,V] →
        DecimalDigits.carry q K = 0 := by
      intro q K ha hK hip
      exact short_forward_nongrowing 3 [11,16,12+c,V] (by decide) (by decide)
        (fun src h => hlarge
          (growing_three_eleven_sixteen_twelve_plus_lower c V hc src h))
        q K ha (by change 5 ≤ K; exact hK) hip
    obtain ⟨e,K,he,hKL,_hw,_hmap,_ho,hno⟩ :=
      actual_nongrowing_five_relation t L 3 11 16 (12+c) V d hL hd hp hmode
    obtain ⟨a,b,f,hs⟩ := ng_three_eleven_sixteen_high_first_two c V _ hno
    have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
    have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hs
    change columnSum e K 0 = 1 at h0
    change columnSum e K 1 = 15 at h1
    have ht := actual_width_four_positive (t-1) K e (by omega) he
    exact False.elim
      (Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
        (t-1) K e ht (by omega) he h0 (by omega))

theorem actual_fourteen_seven_eight_high_fourth_fifth_lower
    (t L c Y : Nat) (d : Nat → Nat) (hL : 6 ≤ L) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [14,7,8,11+4*c,Y]) :
    14+4*c ≤ Y := by
  obtain ⟨S,KS,hS,hKS,_hwS,_hmapS,_hoS,hnoS⟩ :=
    actual_nongrowing_five_relation t L 14 7 8 (11+4*c) Y
      d hL hd hp (by
        intro q K ha _hK hip
        have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
        change nextColumns q K 0 = 14 at hhead
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  obtain ⟨Z,nZ,hnZ,hpS,hcarryZ,hY,hZsmall⟩ :=
    ng_fourteen_seven_eight_high_fourth c Y hc _ hnoS
  obtain ⟨T,KT,hT,hKT,_hwT,_hmapT,_hoT,hnoT⟩ :=
    actual_nongrowing_five_relation (t-1) KS 7 3 14 (5+2*c) Z
      S (by omega) hS hpS (by
        intro q K ha hK hip
        exact short_forward_nongrowing 7 [3,14,5+2*c,Z] (by decide) (by decide)
          (growing_seven_three_fourteen_high_impossible c Z) q K ha
          (by change 5 ≤ K; exact hK) hip)
  obtain ⟨V,nV,hnV,hpT,hcarryV,hZ,hVsmall⟩ :=
    ng_seven_three_fourteen_high_fourth c Z hc _ hnoT
  have hVlower := actual_three_eleven_sixteen_twelve_plus_fifth_lower
    ((t-1)-1) KT c V T (by omega) hc hT hpT
  have hsumV : V+nV < 10 := by
    have hdiv : (V+nV)/10 = 0 := hcarryV
    omega
  have hmodVn : (V+nV)%10 = V+nV := Nat.mod_eq_of_lt hsumV
  change Z = (V+1)%10 + (V+nV)%10 at hZ
  have hZlower : 7+2*c ≤ Z := by
    by_cases hV9 : V = 9
    · have hn0 : nV = 0 := by omega
      have hZ9 : Z = 9 := by simpa only [hV9,hn0] using hZ
      omega
    · have hmodV1 : (V+1)%10 = V+1 := Nat.mod_eq_of_lt (by omega)
      rw [hmodV1,hmodVn] at hZ
      omega
  have hsumZ : Z+nZ < 10 := by
    have hdiv : (Z+nZ)/10 = 0 := hcarryZ
    omega
  have hmodZ : Z%10 = Z := Nat.mod_eq_of_lt (by omega)
  have hmodZn : (Z+nZ)%10 = Z+nZ := Nat.mod_eq_of_lt hsumZ
  change Y = Z%10 + (Z+nZ)%10 at hY
  rw [hmodZ,hmodZn] at hY
  omega

/-- This consumes the original Q fifth equation on the SAME actual R row.
The final terminal bit n is retained independently of the earlier bit nT. -/
theorem actual_final_f_zero_q_r_zero_bit_values
    (t L c d E X Y nT y n : Nat) (digits : Nat → Nat)
    (hL : 6 ≤ L) (hc : c < 2) (hd : d < 2)
    (hnT : nT < 2) (hy : y < 2) (hn : n < 2)
    (hE : E = 4 ∨ E = 5 ∨ E = 7 ∨ E = 9)
    (hcanon : Canonical (orbit 196 t) digits L)
    (hp : wordPrefix (columnSum digits L) 5 = [14,7,8,11+4*c,Y])
    (hXlo : 10*c+1 ≤ X) (hXhi : X ≤ 10*c+8)
    (hvalue : E-1+9*d = 2*(X-10*c)+1+nT)
    (hterminal : SevenColumn.carry Y n = y)
    (hvalueR : X = lowDigit Y 1 + lowDigit (11+4*c) y) :
    y = 1 ∧
      ((c = 0 ∧ d = 1 ∧ E = 7 ∧ X = 7 ∧ Y = 14 ∧ nT = 0) ∨
       (c = 0 ∧ d = 1 ∧ E = 9 ∧ X = 8 ∧ Y = 15 ∧ nT = 0) ∨
       (c = 1 ∧ d = 1 ∧ E = 4 ∧ X = 15 ∧ Y = 18 ∧ nT = 1)) := by
  have _hXlo_preserved := hXlo
  have _hn_preserved := hn
  have hYlower := actual_fourteen_seven_eight_high_fourth_fifth_lower
    t L c Y digits hL hc hcanon hp
  let q := columnSum digits L
  have ha : Admissible L q := canonical_admissible _ _ _ hcanon
  have h4 := congrArg (fun xs : List Nat => xs.getD 4 0) hp
  change q 4 = Y at h4
  have hY : Y < 19 := by
    have hbound := ha.2.2.1 4 (by omega)
    omega
  have hy1 : y = 1 := by
    have hdiv : (Y+n)/10 = y := hterminal
    omega
  refine ⟨hy1,?_⟩
  have hcases : c = 0 ∨ c = 1 := by omega
  rcases hcases with hc0 | hc1
  · have hmodY : (Y+1)%10 = Y-9 := by omega
    have hXeq : X = Y-7 := by
      have hv := hvalueR
      simp only [hc0,hy1,Nat.mul_zero,Nat.add_zero,SevenColumn.lowDigit] at hv
      change X = (Y+1)%10 + 2 at hv
      rw [hmodY] at hv
      omega
    rcases hE with hE4 | hE5 | hE7 | hE9 <;> omega
  · have hY18 : Y = 18 := by omega
    have hX15 : X = 15 := by
      simpa only [hc1,hY18,hy1,SevenColumn.lowDigit] using hvalueR
    rcases hE with hE4 | hE5 | hE7 | hE9 <;> omega

end Actual196FourteenSevenEightHighFourthRestriction

#print axioms Actual196FourteenSevenEightHighFourthRestriction.actual_three_eleven_sixteen_twelve_plus_fifth_lower
#print axioms Actual196FourteenSevenEightHighFourthRestriction.actual_fourteen_seven_eight_high_fourth_fifth_lower
#print axioms Actual196FourteenSevenEightHighFourthRestriction.actual_final_f_zero_q_r_zero_bit_values
