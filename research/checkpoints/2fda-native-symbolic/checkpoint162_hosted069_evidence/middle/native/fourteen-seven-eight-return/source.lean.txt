import P196.Actual196ThreeFourLowFourthObstructions
import P196.Actual196FourteenSevenEightReturnBalances
import P196.Actual196ThreeFourNineEightReturn
import P196.Actual196FourteenSevenEightHighFourthRestriction
import P196.Actual196ThreeTwoObstruction

/-!
The complete SAME five-step R attachment, followed by the supplied middle return.
All three accepted RHigh alternatives are retained at entrance. The emitted-nine
intermediate fifth is included. Four private structural helpers below are exact
zero-novelty copies of accepted HighFourth ab3580a7; original attribution remains.
No additional age hypothesis is used. Root owns all native stages.
-/
namespace Actual196FourteenSevenEightReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196FiveFamilyFinalF
open Actual196ThreeFourLowFourthObstructions
open Actual196ThreeFourNineEightReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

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

private theorem growing_seven_three_fourteen_high_impossible
    (c Z : Nat) (src : List Nat)
    (h : OverflowTail [3,14,5+2*c,Z] src 16 1 1) : False := by
  obtain ⟨a,z,_s1,_hs1,_ha,hz,_hy,hv,_tail⟩ := overflow_uncons h
  simp only [SevenColumn.lowDigit] at hv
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


def FourteenSevenEightReturnHistory
    (t L c Y : Nat) (d : Nat → Nat) : Prop :=
  Canonical (orbit 196 t) d L ∧ 8 ≤ L ∧ c < 2 ∧
    wordPrefix (columnSum d L) 5 = [14,7,8,11+4*c,Y] ∧
    ((c = 0 ∧ (Y = 14 ∨ Y = 15)) ∨ (c = 1 ∧ Y = 18)) ∧
    c = 1 ∧ Y = 18 ∧
  ∃ e1 K1, SameNongrowingFiveStep t L d e1 K1
    [14,7,8,15,18] [7,3,14,7,9] ∧
  ∃ e2 K2, SameNongrowingFiveStep (t-1) K1 e1 e2 K2
    [7,3,14,7,9] [3,11,16,13,9] ∧
  ∃ e3 K3, Canonical (orbit 196 (((t-1)-1)-1)) e3 K3 ∧
    K3+1 = K2 ∧ 7 ≤ K3 ∧
    nextWidth (columnSum e3 K3) K3 = K2 ∧
    (∀ i, i < K2 → nextColumns (columnSum e3 K3) K3 i = columnSum e2 K2 i) ∧
    DecimalDigits.carry (columnSum e3 K3) K3 = 1 ∧
    wordPrefix (columnSum e3 K3) 5 = [12,17,17,14,13] ∧
    OverflowTail [11,16,13,9] (segment (columnSum e3 K3) 1 4) 12 1 1 ∧
  ∃ e4 K4, SameNongrowingFiveStep (((t-1)-1)-1) K3 e3 e4 K4
    [12,17,17,14,13] [6,8,18,16,16] ∧
  ∃ e5 K5, SameNongrowingFiveStep ((((t-1)-1)-1)-1) K4 e4 e5 K5
    [6,8,18,16,16] [3,4,9,8,8] ∧
    ThreeFourNineEightReturnHistory (((((t-1)-1)-1)-1)-1) K5 8 e5

theorem actual_fourteen_seven_eight_return_history
    (t L c Y : Nat) (d : Nat → Nat) (hL : 8 ≤ L) (hc : c < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 5 = [14,7,8,11+4*c,Y])
    (hcases : (c = 0 ∧ (Y = 14 ∨ Y = 15)) ∨ (c = 1 ∧ Y = 18)) :
    FourteenSevenEightReturnHistory t L c Y d := by
  obtain ⟨e1,K1,he1,hK1L,hw1,hmap1,ho1,hno1⟩ :=
    actual_nongrowing_five_relation t L 14 7 8 (11+4*c) Y d
      (by omega) hd hp (by
        intro q K ha _hK hip
        have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
        change nextColumns q K 0 = 14 at hhead
        exact forward_head_gt_ten_nongrowing q K ha (by omega))
  obtain ⟨Z,n1,hn1,hp1,hrevZ,hcolZ,hZ⟩ :=
    ng_fourteen_seven_eight_high_fourth c Y hc _ hno1
  obtain ⟨e2,K2,he2,hK2K1,hw2,hmap2,ho2,hno2⟩ :=
    actual_nongrowing_five_relation (t-1) K1 7 3 14 (5+2*c) Z e1
      (by omega) he1 hp1 (by
        intro q K ha hK hip
        exact short_forward_nongrowing 7 [3,14,5+2*c,Z]
          (by decide) (by decide)
          (growing_seven_three_fourteen_high_impossible c Z)
          q K ha (by change 5 ≤ K; exact hK) hip)
  obtain ⟨V,n2,hn2,hp2,hrevV,hcolV,hV⟩ :=
    ng_seven_three_fourteen_high_fourth c Z hc _ hno2
  have hselected := initial_selected_fifth_values c Y Z V n1 n2
    hc hZ hV hn1 hn2 hcases hrevZ hcolZ hrevV hcolV
  have hVcases : V = 3+c ∨ (c = 1 ∧ V = 9) := by
    rcases hselected with ⟨hc0,_hZ7,hV3⟩ | ⟨hc1,_hY18,_hZ9,hVlast⟩
    · exact Or.inl (by omega)
    · rcases hVlast with hV4 | hV9
      · exact Or.inl (by omega)
      · exact Or.inr ⟨hc1,hV9⟩
  have ht2 := actual_width_four_positive ((t-1)-1) K2 e2 (by omega) he2
  obtain ⟨e3,K3,he3,hw3,hmap3⟩ :=
    ZeroGapASecondActual.previous_columns ((t-1)-1) K2 e2 ht2 he2
  let q3 := columnSum e3 K3
  have ha3 : Admissible K3 q3 := canonical_admissible _ _ _ he3
  change nextWidth q3 K3 = K2 at hw3
  have hmax3 : nextWidth q3 K3 ≤ K3+1 := by
    unfold nextWidth
    split <;> omega
  have hK3 : 7 ≤ K3 := by omega
  have hip3 := (image_five q3 K3 K2 e2 (by omega) hmap3).trans hp2
  have ho3 : DecimalDigits.carry q3 K3 = 1 := by
    by_cases hz : DecimalDigits.carry q3 K3 = 0
    · have hno := Actual196FourteenSourceEighteenZeroReturn.nongrowing_prefix
        q3 K3 5 [3,11,16,12+c,V] ha3 (by omega) hz hip3
      obtain ⟨A,B,C,hs⟩ := ng_three_eleven_sixteen_high_first_two c V _ hno
      have h0 := congrArg (fun xs : List Nat => xs.getD 0 0) hs
      have h1 := congrArg (fun xs : List Nat => xs.getD 1 0) hs
      change columnSum e3 K3 0 = 1 at h0
      change columnSum e3 K3 1 = 15 at h1
      have ht3 := actual_width_four_positive (((t-1)-1)-1) K3 e3 (by omega) he3
      exact False.elim
        (Actual196FourteenSourceNineReturnSlice.actual_one_large_impossible
          (((t-1)-1)-1) K3 e3 ht3 (by omega) he3 h0 (by omega))
    · have hbit := DecimalDigits.carry_bounded q3 K3 ha3.2.2.1 K3 (Nat.le_refl K3)
      omega
  have hK3K2 : K3+1 = K2 := by simpa [nextWidth,ho3] using hw3
  obtain ⟨hzero3,htail3⟩ := growing_five_frame 3 11 16 (12+c) V
    q3 K3 ha3 (by omega) ho3 hip3
  change q3 0 = 12 at hzero3
  change OverflowTail [11,16,12+c,V] (segment q3 1 4) 12 1 1 at htail3
  obtain ⟨a,b,r,F,z,_m,ha,hb,hr,_hF,hz,_hm,hs3,_hrevC,_hcolF,_hrevF,hGcases⟩ :=
    growing_three_eleven_sixteen_selected_source c V hc hVcases _ htail3
  have hp3 := prefix_five_of_tail q3 12 (8+9*a) (8+9*b) (4+c+9*r) F hzero3 hs3
  obtain ⟨e4,K4,he4,hK4K3,hw4,hmap4,ho4,hno4⟩ :=
    actual_nongrowing_five_relation (((t-1)-1)-1) K3
      12 (8+9*a) (8+9*b) (4+c+9*r) F e3
      (by omega) he3 hp3 (by
        intro q K had _hK hip
        have hhead := congrArg (fun xs : List Nat => xs.headD 0) hip
        change nextColumns q K 0 = 12 at hhead
        exact forward_head_gt_ten_nongrowing q K had (by omega))
  obtain ⟨D,E,n4,m4,hD,hE,hn4,hm4,hp4,hrevD,hcolD,hrevE,hcolE⟩ :=
    ng_twelve_eight_family_five a b (4+c+9*r) F ha hb _ hno4
  have ha1 : a = 1 := by
    by_cases hzero : a = 0
    · have hshort : wordPrefix (columnSum e4 K4) 3 = [6,4,4+4*b] := by
        simpa only [hzero,Nat.mul_zero,Nat.add_zero] using
          (first_three_of_five (columnSum e4 K4) 6 (4+4*a) (4+10*a+4*b) D E hp4)
      exact False.elim (Actual196TwoFourteenOuterOneZero.actual_six_four_bounded_impossible
        ((((t-1)-1)-1)-1) K4 (4+4*b) e4 (by omega) (by omega) he4 hshort)
    · omega
  have hb1 : b = 1 := by
    by_cases hzero : b = 0
    · have hrev : SevenColumn.carry D n4 = 0 := by simpa only [hzero] using hrevD
      have hcol : 4+c+9*r = lowDigit D 1 + lowDigit D n4 := by
        simpa only [ha1] using hcolD
      have hDsmall : D ≤ 8 := by
        have hDdiv : (D+n4)/10 = 0 := hrev
        have hDle : D ≤ 9 := by omega
        by_cases hD9 : D = 9
        · have hn4zero : n4 = 0 := by
            rw [hD9] at hDdiv
            omega
          rw [hD9,hn4zero] at hcol
          change 4+c+9*r = 9 at hcol
          omega
        · omega
      have hshort : wordPrefix (columnSum e4 K4) 4 = [6,8,14,D] := by
        simpa only [ha1,hzero,Nat.mul_zero,Nat.mul_one,Nat.add_zero] using
          (first_four_of_five (columnSum e4 K4) 6 (4+4*a) (4+10*a+4*b) D E hp4)
      exact False.elim (actual_six_eight_fourteen_low_fourth_impossible
        ((((t-1)-1)-1)-1) K4 D e4 (by omega) hDsmall he4 hshort)
    · omega
  have hp4' : wordPrefix (columnSum e4 K4) 5 = [6,8,18,D,E] := by
    simpa only [ha1,hb1,Nat.mul_one] using hp4
  have hrevD' : SevenColumn.carry D n4 = 1 := by simpa only [hb1] using hrevD
  have hcolD' : 4+c+9*r = lowDigit D 1 + lowDigit D n4 := by simpa only [ha1] using hcolD
  have hcolE' : F = lowDigit E (SevenColumn.carry D 1) + lowDigit E m4 := by
    simpa only [ha1] using hcolE
  obtain ⟨e5,K5,he5,hK5K4,hw5,hmap5,ho5,hno5⟩ :=
    actual_nongrowing_five_relation ((((t-1)-1)-1)-1) K4 6 8 18 D E e4
      (by omega) he4 hp4' (by
        intro q K had hK hip
        exact short_forward_nongrowing 6 [8,18,D,E] (by decide) (by decide)
          (fun src h => growing_six_eight_high_impossible 18 [D,E] src (by decide) h)
          q K had (by change 5 ≤ K; exact hK) hip)
  obtain ⟨U,W,n5,m5,hU,hW,hn5,hm5,hp5,hrevU,hcolU,hrevW,hcolW⟩ :=
    ng_six_eight_eighteen_five D E _ hno5

  have hfixed :
      c = 1 ∧ Y = 18 ∧ Z = 9 ∧ V = 9 ∧ r = 1 ∧ z = 1 ∧
      F = 13 ∧ D = 16 ∧ E = 16 ∧ U = 8 ∧ W = 8 ∧
      ThreeFourNineEightReturnHistory (((((t-1)-1)-1)-1)-1) K5 W e5 := by
    rcases hGcases with ⟨_hVsmall,hr1,_hz0,hF9⟩ | ⟨hc1,hV9,hFform⟩
    · have hcol13 : 13+c = lowDigit D 1 + lowDigit D n4 := by omega
      have hE9 : 9 = lowDigit E (SevenColumn.carry D 1) + lowDigit E m4 := by
        simpa only [hF9] using hcolE'
      obtain ⟨hD16,_hn4c,hElo,hEhi⟩ :=
        high_first_terminal_values c D E n4 m4 hc hD hE hn4 hm4 hrevD' hcol13 hrevE hE9
      have hU16 : 16 = lowDigit U 0 + lowDigit U n5 := by
        simpa only [hD16] using hcolU
      obtain ⟨hU8,_hn50,hWlo,hWhi⟩ :=
        lower_first_terminal_values E U W n5 m5 hElo hEhi hU hW hn5 hm5
          hrevU hU16 hrevW hcolW
      have hmiddle : wordPrefix (columnSum e5 K5) 5 = [3,4,9,8,W] := by
        simpa only [hU8] using hp5
      have hreturn := actual_three_four_nine_eight_return_history
        (((((t-1)-1)-1)-1)-1) K5 W e5 (by omega) (by omega) (by omega) he5 hmiddle
      have hW8 := hreturn.2.2.2.2.2.1
      omega
    · have hcol5 : 5+9*r = lowDigit D 1 + lowDigit D n4 := by
        simpa only [hc1] using hcolD'
      have hEform : 4+9*z = lowDigit E (SevenColumn.carry D 1) + lowDigit E m4 := by
        simpa only [hFform] using hcolE'
      obtain ⟨hDform,_hn4r,hEvalue⟩ :=
        high_second_terminal_values r z D E n4 m4 hr hz hD hE hn4 hm4
          hrevD' hcol5 hrevE hEform
      have hUform : 12+4*r = lowDigit U 0 + lowDigit U n5 := by
        simpa only [hDform] using hcolU
      have hWform : 1+10*r+5*z =
          lowDigit W (SevenColumn.carry U 0) + lowDigit W m5 := by
        simpa only [hEvalue] using hcolW
      obtain ⟨hUvalue,_hn50,hWvalue⟩ :=
        lower_second_terminal_values r z U W n5 m5 hr hz hU hW hn5 hm5
          hrevU hUform hrevW hWform
      have hr1 : r = 1 := by
        by_cases hr0 : r = 0
        · have hU6 : U = 6 := by omega
          have hshort : wordPrefix (columnSum e5 K5) 4 = [3,4,1+8,6] := by
            simpa only [hU6] using (first_four_of_five (columnSum e5 K5) 3 4 9 U W hp5)
          exact False.elim (actual_three_four_middle_low_fourth_impossible
            (((((t-1)-1)-1)-1)-1) K5 8 6 e5 (by omega)
              (by decide) (by decide) (by decide) he5 hshort)
        · omega
      have hU8 : U = 8 := by omega
      have hmiddle : wordPrefix (columnSum e5 K5) 5 = [3,4,9,8,W] := by
        simpa only [hU8] using hp5
      have hreturn := actual_three_four_nine_eight_return_history
        (((((t-1)-1)-1)-1)-1) K5 W e5 (by omega) (by omega) (by omega) he5 hmiddle
      have hW8 := hreturn.2.2.2.2.2.1
      have hz1 : z = 1 := by omega
      have hYZ : Y = 18 ∧ Z = 9 := by
        rcases hselected with ⟨hc0,_hZ7,_hV3⟩ | ⟨_hc1,hY18,hZ9,_hVlast⟩
        · omega
        · exact ⟨hY18,hZ9⟩
      exact ⟨hc1,hYZ.1,hYZ.2,hV9,hr1,hz1,
        by omega,by omega,by omega,hU8,hW8,hreturn⟩
  obtain ⟨hc1,hY18,hZ9,hV9,hr1,_hz1,hF13,hD16,hE16,hU8,hW8,hreturn⟩ := hfixed
  have hpfixed : wordPrefix (columnSum d L) 5 = [14,7,8,15,18] := by
    simpa only [hc1,hY18,Nat.mul_one] using hp
  have hp1fixed : wordPrefix (columnSum e1 K1) 5 = [7,3,14,7,9] := by
    simpa only [hc1,hZ9,Nat.mul_one] using hp1
  have hp2fixed : wordPrefix (columnSum e2 K2) 5 = [3,11,16,13,9] := by
    simpa only [hc1,hV9] using hp2
  have hp3fixed : wordPrefix (columnSum e3 K3) 5 = [12,17,17,14,13] := by
    simpa only [ha1,hb1,hc1,hr1,hF13,Nat.mul_one] using hp3
  have hp4fixed : wordPrefix (columnSum e4 K4) 5 = [6,8,18,16,16] := by
    simpa only [hD16,hE16] using hp4'
  have hp5fixed : wordPrefix (columnSum e5 K5) 5 = [3,4,9,8,8] := by
    simpa only [hU8,hW8] using hp5
  have hno1fixed : NoOverflow [14,7,8,15,18] (wordPrefix (columnSum e1 K1) 5) 0 0 := by
    simpa only [hc1,hY18,Nat.mul_one] using hno1
  have hno2fixed : NoOverflow [7,3,14,7,9] (wordPrefix (columnSum e2 K2) 5) 0 0 := by
    simpa only [hc1,hZ9,Nat.mul_one] using hno2
  have htail3fixed : OverflowTail [11,16,13,9] (segment (columnSum e3 K3) 1 4) 12 1 1 := by
    simpa only [hc1,hV9] using htail3
  have hno4fixed : NoOverflow [12,17,17,14,13] (wordPrefix (columnSum e4 K4) 5) 0 0 := by
    simpa only [ha1,hb1,hc1,hr1,hF13,Nat.mul_one] using hno4
  have hno5fixed : NoOverflow [6,8,18,16,16] (wordPrefix (columnSum e5 K5) 5) 0 0 := by
    simpa only [hD16,hE16] using hno5
  have hreturnfixed : ThreeFourNineEightReturnHistory
      (((((t-1)-1)-1)-1)-1) K5 8 e5 := by
    simpa only [hW8] using hreturn
  exact ⟨hd,hL,hc,hp,hcases,hc1,hY18,
    e1,K1,⟨he1,hK1L,hw1,hmap1,ho1,hpfixed,hp1fixed,hno1fixed⟩,
    e2,K2,⟨he2,hK2K1,hw2,hmap2,ho2,hp1fixed,hp2fixed,hno2fixed⟩,
    e3,K3,he3,hK3K2,hK3,hw3,hmap3,ho3,hp3fixed,htail3fixed,
    e4,K4,⟨he4,hK4K3,hw4,hmap4,ho4,hp3fixed,hp4fixed,hno4fixed⟩,
    e5,K5,⟨he5,hK5K4,hw5,hmap5,ho5,hp4fixed,hp5fixed,hno5fixed⟩,
    hreturnfixed⟩

theorem fourteen_seven_eight_return_endpoint
    (t L c Y : Nat) (d : Nat → Nat)
    (history : FourteenSevenEightReturnHistory t L c Y d) :
    c = 1 ∧ Y = 18 ∧ ∃ e K, Canonical (orbit 196 (t-12)) e K ∧
      K+3 = L ∧ 8 ≤ K ∧ t-12 < t ∧ K < L ∧
      wordPrefix (columnSum e K) 4 = [2,14,11,17] := by
  obtain ⟨_hd,_hL,_hc,_hp,_hcases,hc1,hY18,
    e1,K1,hstep1,e2,K2,hstep2,
    e3,K3,_he3,hK3K2,_hK3,_hw3,_hmap3,_ho3,_hp3,_htail3,
    e4,K4,hstep4,e5,K5,hstep5,hreturn⟩ := history
  have hK1L := hstep1.2.1
  have hK2K1 := hstep2.2.1
  have hK4K3 := hstep4.2.1
  have hK5K4 := hstep5.2.1
  obtain ⟨_hW8,e,K,he,hKK5,hK,_htold,_hwidthold,hprefix⟩ :=
    three_four_nine_eight_return_endpoint (((((t-1)-1)-1)-1)-1) K5 8 e5 hreturn
  have htime : ((((((t-1)-1)-1)-1)-1)-7) = t-12 := by omega
  have he' : Canonical (orbit 196 (t-12)) e K := by
    simpa only [htime] using he
  have ht := actual_width_four_positive (t-12) K e (by omega) he'
  exact ⟨hc1,hY18,e,K,he',by omega,hK,by omega,by omega,hprefix⟩

end Actual196FourteenSevenEightReturn

#print axioms Actual196FourteenSevenEightReturn.actual_fourteen_seven_eight_return_history
#print axioms Actual196FourteenSevenEightReturn.fourteen_seven_eight_return_endpoint
