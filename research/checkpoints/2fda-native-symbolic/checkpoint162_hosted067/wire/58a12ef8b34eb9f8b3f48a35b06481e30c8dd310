import P196.Actual196FiveFamilyFinalFBalances

/-!
Exact growing and nongrowing frames for the five-step R attachment.
The five-uncons view is an exact attributed private copy of the new return
support. Initial-column inverses reuse accepted uniqueness.
Source-only preparation; no native or inverse-certificate evaluation.
-/
namespace Actual196FourteenSevenEightReturn

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection Direct196Overflow
open OverflowCarryNormalization SevenColumn Agent124.FastPred
open Actual196FourteenSourceEighteenZeroReturn
open Actual196BSecondNongrowingRootOneNongrowingUniqueness
open Actual196BSecondNongrowingRootOneGrowingRestriction
open Actual196BSecondNongrowingRootOneLowReturnObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem nongrowing_five_view
    (u v w x y : Nat) (s : List Nat)
    (h : NoOverflow [u,v,w,x,y] s 0 0) :
    ∃ A B C D E p q r n m,
      s = [A,B,C,D,E] ∧ A < 19 ∧ B < 19 ∧ C < 19 ∧ D < 19 ∧ E < 19 ∧
      p < 2 ∧ q < 2 ∧ r < 2 ∧ n < 2 ∧ m < 2 ∧
      SevenColumn.carry A p = 0 ∧ u = lowDigit A 0 + lowDigit A p ∧
      SevenColumn.carry B q = p ∧
        v = lowDigit B (SevenColumn.carry A 0) + lowDigit B q ∧
      SevenColumn.carry C r = q ∧
        w = lowDigit C (SevenColumn.carry B (SevenColumn.carry A 0)) + lowDigit C r ∧
      SevenColumn.carry D n = r ∧
        x = lowDigit D (SevenColumn.carry C
          (SevenColumn.carry B (SevenColumn.carry A 0))) + lowDigit D n ∧
      SevenColumn.carry E m = n ∧
        y = lowDigit E (SevenColumn.carry D (SevenColumn.carry C
          (SevenColumn.carry B (SevenColumn.carry A 0)))) + lowDigit E m := by
  obtain ⟨A,p,_s1,hs0,hA,hp,hy0,hv0,tail0⟩ := nongrowing_uncons h
  obtain ⟨B,q,_s2,hs1,hB,hq,hy1,hv1,tail1⟩ := nongrowing_uncons tail0
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := nongrowing_uncons tail1
  obtain ⟨D,n,_s4,hs3,hD,hn,hy3,hv3,tail3⟩ := nongrowing_uncons tail2
  obtain ⟨E,m,_s5,hs4,hE,hm,hy4,hv4,tail4⟩ := nongrowing_uncons tail3
  cases tail4
  exact ⟨A,B,C,D,E,p,q,r,n,m,by rw [hs0,hs1,hs2,hs3,hs4],
    hA,hB,hC,hD,hE,hp,hq,hr,hn,hm,hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3,hy4,hv4⟩

theorem growing_three_eleven_sixteen_selected_source
    (c V : Nat) (hc : c < 2)
    (hV : V = 3+c ∨ (c = 1 ∧ V = 9)) (src : List Nat)
    (h : OverflowTail [11,16,12+c,V] src 12 1 1) :
    ∃ a b r F z m, a < 2 ∧ b < 2 ∧ r < 2 ∧ F < 19 ∧ z < 2 ∧ m < 2 ∧
      src = [8+9*a,8+9*b,4+c+9*r,F] ∧
      SevenColumn.carry (4+c+9*r) z = r ∧
      V = lowDigit F r + lowDigit (4+c+9*r) z ∧
      SevenColumn.carry F m = z ∧
      ((V = 3+c ∧ r = 1 ∧ z = 0 ∧ F = 9) ∨
       (c = 1 ∧ V = 9 ∧ F = 4+9*z)) := by
  obtain ⟨A,a,_s1,hs0,hA,ha,hy0,hv0,tail0⟩ := overflow_uncons h
  obtain ⟨r0,hr0,hrev0⟩ := tail0.outer_carry
  obtain ⟨hAeq,hlowA⟩ := growing_source_balance 3 8 1 A a r0
    (by decide) (by decide) (by decide) hA ha hr0 hy0 hv0 hrev0
  rw [hlowA,hAeq] at tail0
  obtain ⟨B,b,_s2,hs1,hB,hb,hy1,hv1,tail1⟩ := overflow_uncons tail0
  obtain ⟨r1,hr1,hrev1⟩ := tail1.outer_carry
  obtain ⟨hBeq,hlowB⟩ := growing_source_balance 8 8 a B b r1
    (by decide) (by decide) ha hB hb hr1 hy1 hv1 hrev1
  rw [hlowB,hBeq] at tail1
  obtain ⟨C,r,_s3,hs2,hC,hr,hy2,hv2,tail2⟩ := overflow_uncons tail1
  obtain ⟨r2,hr2,hrev2⟩ := tail2.outer_carry
  have hv2' : 8+(4+c) = lowDigit C b + lowDigit (8+9*b) r := by omega
  obtain ⟨hCeq,hlowC⟩ := growing_source_balance 8 (4+c) b C r r2
    (by omega) (by omega) hb hC hr hr2 hy2 hv2' hrev2
  rw [hlowC,hCeq] at tail2
  obtain ⟨F,z,_s4,hs3,hF,hz,hy3,hv3,tail3⟩ := overflow_uncons tail2
  obtain ⟨m,hm,hrev3⟩ := tail3.outer_carry
  have hcases : (V = 3+c ∧ r = 1 ∧ z = 0 ∧ F = 9) ∨
      (c = 1 ∧ V = 9 ∧ F = 4+9*z) := by
    rcases hV with hsmall | ⟨hc1,hV9⟩
    · have heq : (4+c)-1 = lowDigit F r + lowDigit (4+c+9*r) z := by omega
      obtain ⟨hr1,hz0,hF9,_hlowF⟩ :=
        growing_minus_one_balance (4+c) r F z (by omega) hr hF hz hy3 heq
      exact Or.inl ⟨hsmall,hr1,hz0,hF9⟩
    · have hy : SevenColumn.carry (5+9*r) z = r := by simpa only [hc1] using hy3
      have heq : 5+4 = lowDigit F r + lowDigit (5+9*r) z := by
        simpa only [hc1,hV9] using hv3
      obtain ⟨hFeq,_hlowF⟩ := growing_source_balance 5 4 r F z m
        (by decide) (by decide) hr hF hz hm hy heq hrev3
      exact Or.inr ⟨hc1,hV9,hFeq⟩
  cases tail3
  exact ⟨a,b,r,F,z,m,ha,hb,hr,hF,hz,hm,
    by simpa only [hAeq,hBeq,hCeq] using
      (show src = [A,B,C,F] by rw [hs0,hs1,hs2,hs3]),
    hy3,hv3,hrev3,hcases⟩

theorem ng_twelve_eight_family_five
    (a b C F : Nat) (ha : a < 2) (hb : b < 2) (src : List Nat)
    (h : NoOverflow [12,8+9*a,8+9*b,C,F] src 0 0) :
    ∃ D E n m, D < 19 ∧ E < 19 ∧ n < 2 ∧ m < 2 ∧
      src = [6,4+4*a,4+10*a+4*b,D,E] ∧
      SevenColumn.carry D n = b ∧
      C = lowDigit D a + lowDigit D n ∧
      SevenColumn.carry E m = n ∧
      F = lowDigit E (SevenColumn.carry D a) + lowDigit E m := by
  obtain ⟨A,B,T,D,E,p,q,r,n,m,hs,hA,hB,hT,hD,hE,hp,hq,hr,hn,hm,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3,hy4,hv4⟩ :=
    nongrowing_five_view 12 (8+9*a) (8+9*b) C F src h
  obtain ⟨hAeq,hpeq,hlowA⟩ := nongrowing_inverse_unique 12 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hA6 : A = 6 := by simpa using hAeq
  have hp0 : p = 0 := by simpa using hpeq
  rw [hlowA] at hv1
  rw [hp0] at hy1
  obtain ⟨hBeq,hqeq,hlowB⟩ := nongrowing_inverse_unique (8+9*a) B 0 0 q
    (by omega) (by omega) (by omega) hB (by decide) hq hy1 hv1
  have hBform : B = 4+4*a ∧ q = a := by
    have hacases : a = 0 ∨ a = 1 := by omega
    rcases hacases with rfl | rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero] at hBeq hqeq ⊢ <;>
      constructor <;> omega
  rw [hlowA,hlowB] at hv2
  rw [hBform.2] at hy2
  obtain ⟨hTeq,hreq,hlowT⟩ := nongrowing_inverse_unique (8+9*b) T 0 a r
    (by omega) (by omega) (by omega) hT (by decide) hr hy2 hv2
  have hTform : T = 4+10*a+4*b ∧ r = b := by
    have hbcases : b = 0 ∨ b = 1 := by omega
    rcases hbcases with rfl | rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero] at hTeq hreq ⊢ <;>
      constructor <;> omega
  rw [hTform.2] at hy3
  rw [hlowA,hlowB,hlowT] at hv3 hv4
  refine ⟨D,E,n,m,hD,hE,hn,hm,?_,hy3,hv3,hy4,hv4⟩
  simpa only [hA6,hBform.1,hTform.1] using hs

theorem ng_six_eight_eighteen_five
    (D E : Nat) (src : List Nat)
    (h : NoOverflow [6,8,18,D,E] src 0 0) :
    ∃ V W n m, V < 19 ∧ W < 19 ∧ n < 2 ∧ m < 2 ∧
      src = [3,4,9,V,W] ∧
      SevenColumn.carry V n = 0 ∧
      D = lowDigit V 0 + lowDigit V n ∧
      SevenColumn.carry W m = n ∧
      E = lowDigit W (SevenColumn.carry V 0) + lowDigit W m := by
  obtain ⟨A,B,T,V,W,p,q,r,n,m,hs,hA,hB,hT,hV,hW,hp,hq,hr,hn,hm,
    hy0,hv0,hy1,hv1,hy2,hv2,hy3,hv3,hy4,hv4⟩ :=
    nongrowing_five_view 6 8 18 D E src h
  obtain ⟨hAeq,hpeq,hlowA⟩ := nongrowing_inverse_unique 6 A 0 0 p
    (by decide) (by decide) (by decide) hA (by decide) hp hy0 hv0
  have hA3 : A = 3 := by simpa using hAeq
  have hp0 : p = 0 := by simpa using hpeq
  rw [hlowA] at hv1
  rw [hp0] at hy1
  obtain ⟨hBeq,hqeq,hlowB⟩ := nongrowing_inverse_unique 8 B 0 0 q
    (by decide) (by decide) (by decide) hB (by decide) hq hy1 hv1
  have hB4 : B = 4 := by simpa using hBeq
  have hq0 : q = 0 := by simpa using hqeq
  rw [hlowA,hlowB] at hv2
  rw [hq0] at hy2
  have hTform : T = 9 ∧ r = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy2 hv2
    omega
  have hlowT : SevenColumn.carry T 0 = 0 := by
    rw [hTform.1]
    rfl
  rw [hTform.2] at hy3
  rw [hlowA,hlowB,hlowT] at hv3 hv4
  refine ⟨V,W,n,m,hV,hW,hn,hm,?_,hy3,hv3,hy4,hv4⟩
  simpa only [hA3,hB4,hTform.1] using hs

theorem high_first_terminal_values
    (c D E n m : Nat) (hc : c < 2) (hD : D < 19) (hE : E < 19)
    (hn : n < 2) (hm : m < 2)
    (hrevD : SevenColumn.carry D n = 1)
    (hcolD : 13+c = lowDigit D 1 + lowDigit D n)
    (hrevE : SevenColumn.carry E m = n)
    (hcolE : 9 = lowDigit E (SevenColumn.carry D 1) + lowDigit E m) :
    D = 16 ∧ n = c ∧ 4 ≤ E ∧ E ≤ 14 := by
  have _hc_preserved := hc
  have _hD_preserved := hD
  have _hE_preserved := hE
  have _hn_preserved := hn
  have _hm_preserved := hm
  have hfirst : D = 16 ∧ n = c := by
    have hcases : c = 0 ∨ c = 1 := by omega
    rcases hcases with rfl | rfl <;>
      simp only [Nat.add_zero,SevenColumn.carry,SevenColumn.lowDigit] at hrevD hcolD <;>
      constructor <;> omega
  have hlowD : SevenColumn.carry D 1 = 1 := by
    rw [hfirst.1]
    rfl
  rw [hlowD] at hcolE
  have hbounds : 4 ≤ E ∧ E ≤ 14 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hrevE hcolE
    constructor <;> omega
  exact ⟨hfirst.1,hfirst.2,hbounds.1,hbounds.2⟩

theorem high_second_terminal_values
    (r z D E n m : Nat) (hr : r < 2) (hz : z < 2)
    (hD : D < 19) (hE : E < 19) (hn : n < 2) (hm : m < 2)
    (hrevD : SevenColumn.carry D n = 1)
    (hcolD : 5+9*r = lowDigit D 1 + lowDigit D n)
    (hrevE : SevenColumn.carry E m = n)
    (hcolE : 4+9*z = lowDigit E (SevenColumn.carry D 1) + lowDigit E m) :
    D = 12+4*r ∧ n = r ∧ E = 1+10*r+5*z := by
  have _hr_preserved := hr
  have _hz_preserved := hz
  have _hD_preserved := hD
  have _hE_preserved := hE
  have _hn_preserved := hn
  have _hm_preserved := hm
  have hfirst : D = 12+4*r ∧ n = r := by
    have hcases : r = 0 ∨ r = 1 := by omega
    rcases hcases with rfl | rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,
        SevenColumn.carry,SevenColumn.lowDigit] at hrevD hcolD ⊢ <;>
      constructor <;> omega
  have hlowD : SevenColumn.carry D 1 = 1 := by
    rw [hfirst.1]
    simp only [SevenColumn.carry]
    omega
  rw [hlowD] at hcolE
  rw [hfirst.2] at hrevE
  have hlast : E = 1+10*r+5*z := by
    have hrcases : r = 0 ∨ r = 1 := by omega
    have hzcases : z = 0 ∨ z = 1 := by omega
    rcases hrcases with rfl | rfl <;>
      rcases hzcases with rfl | rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,
        SevenColumn.carry,SevenColumn.lowDigit] at hrevE hcolE ⊢ <;> omega
  exact ⟨hfirst.1,hfirst.2,hlast⟩

theorem lower_first_terminal_values
    (E V W n m : Nat) (hElo : 4 ≤ E) (hEhi : E ≤ 14)
    (hV : V < 19) (hW : W < 19) (hn : n < 2) (hm : m < 2)
    (hrevV : SevenColumn.carry V n = 0)
    (hcolV : 16 = lowDigit V 0 + lowDigit V n)
    (hrevW : SevenColumn.carry W m = n)
    (hcolW : E = lowDigit W (SevenColumn.carry V 0) + lowDigit W m) :
    V = 8 ∧ n = 0 ∧ 2 ≤ W ∧ W ≤ 7 := by
  have _hElo_preserved := hElo
  have _hEhi_preserved := hEhi
  have _hV_preserved := hV
  have _hW_preserved := hW
  have _hn_preserved := hn
  have _hm_preserved := hm
  have hfirst : V = 8 ∧ n = 0 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hrevV hcolV
    constructor <;> omega
  have hlowV : SevenColumn.carry V 0 = 0 := by
    rw [hfirst.1]
    rfl
  rw [hlowV] at hcolW
  rw [hfirst.2] at hrevW
  have hbounds : 2 ≤ W ∧ W ≤ 7 := by
    simp only [SevenColumn.carry,SevenColumn.lowDigit] at hrevW hcolW
    constructor <;> omega
  exact ⟨hfirst.1,hfirst.2,hbounds.1,hbounds.2⟩

theorem lower_second_terminal_values
    (r z V W n m : Nat) (hr : r < 2) (hz : z < 2)
    (hV : V < 19) (hW : W < 19) (hn : n < 2) (hm : m < 2)
    (hrevV : SevenColumn.carry V n = 0)
    (hcolV : 12+4*r = lowDigit V 0 + lowDigit V n)
    (hrevW : SevenColumn.carry W m = n)
    (hcolW : 1+10*r+5*z =
      lowDigit W (SevenColumn.carry V 0) + lowDigit W m) :
    V = 6+2*r ∧ n = 0 ∧ W = 5*r+3*z := by
  have _hr_preserved := hr
  have _hz_preserved := hz
  have _hV_preserved := hV
  have _hW_preserved := hW
  have _hn_preserved := hn
  have _hm_preserved := hm
  have hfirst : V = 6+2*r ∧ n = 0 := by
    have hrcases : r = 0 ∨ r = 1 := by omega
    rcases hrcases with rfl | rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,
        SevenColumn.carry,SevenColumn.lowDigit] at hrevV hcolV ⊢ <;>
      constructor <;> omega
  have hlowV : SevenColumn.carry V 0 = 0 := by
    rw [hfirst.1]
    simp only [SevenColumn.carry]
    omega
  rw [hlowV] at hcolW
  rw [hfirst.2] at hrevW
  have hlast : W = 5*r+3*z := by
    have hrcases : r = 0 ∨ r = 1 := by omega
    have hzcases : z = 0 ∨ z = 1 := by omega
    rcases hrcases with rfl | rfl <;>
      rcases hzcases with rfl | rfl <;>
      simp only [Nat.mul_zero,Nat.mul_one,Nat.add_zero,
        SevenColumn.carry,SevenColumn.lowDigit] at hrevW hcolW ⊢ <;> omega
  exact ⟨hfirst.1,hfirst.2,hlast⟩

theorem initial_selected_fifth_values
    (c Y Z V a b : Nat) (hc : c < 2) (hZ : Z ≤ 9) (hV : V ≤ 9)
    (ha : a < 2) (hb : b < 2)
    (hcases : (c = 0 ∧ (Y = 14 ∨ Y = 15)) ∨ (c = 1 ∧ Y = 18))
    (hrevZ : SevenColumn.carry Z a = 0)
    (hcolZ : Y = lowDigit Z 0 + lowDigit Z a)
    (hrevV : SevenColumn.carry V b = 0)
    (hcolV : Z = lowDigit V 1 + lowDigit V b) :
    (c = 0 ∧ Z = 7 ∧ V = 3) ∨
      (c = 1 ∧ Y = 18 ∧ Z = 9 ∧ (V = 4 ∨ V = 9)) := by
  have _hc_preserved := hc
  have _hZ_preserved := hZ
  have _hV_preserved := hV
  have _ha_preserved := ha
  have _hb_preserved := hb
  simp only [SevenColumn.carry,SevenColumn.lowDigit] at hrevZ hcolZ hrevV hcolV
  rcases hcases with ⟨hc0,hY⟩ | ⟨hc1,hY18⟩
  · rcases hY with hY14 | hY15 <;> apply Or.inl <;> omega
  · apply Or.inr
    omega

end Actual196FourteenSevenEightReturn

#print axioms Actual196FourteenSevenEightReturn.growing_three_eleven_sixteen_selected_source
#print axioms Actual196FourteenSevenEightReturn.ng_twelve_eight_family_five
#print axioms Actual196FourteenSevenEightReturn.ng_six_eight_eighteen_five
#print axioms Actual196FourteenSevenEightReturn.high_first_terminal_values
#print axioms Actual196FourteenSevenEightReturn.high_second_terminal_values
#print axioms Actual196FourteenSevenEightReturn.lower_first_terminal_values
#print axioms Actual196FourteenSevenEightReturn.lower_second_terminal_values
#print axioms Actual196FourteenSevenEightReturn.initial_selected_fifth_values
