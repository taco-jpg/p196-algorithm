import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSixthColumnReturn

/-!
SOURCE_ONLY_NATIVE_PENDING.

This consequence retains the complete sixth-column return on the SAME
four rows and the same three finite joins. It excludes only widths11,
12 and13 using the actual centre symmetry, centre parity and carry
identities already present in those rows. No new caller premise, age,
canonical choice, source census or native computation is introduced.

The bound is sharp for the existing finite width13-to14 control in
10c43612104c212b8f13d577a6d68b7f6c7e110a. That control is a separate
finite result and does not assert actual196 occurrence.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSharpWidths

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSixthColumnReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

theorem four_incoming_ten_four_eighteen_nine_sharp_widths
    (v c b a : Nat → Nat) (V C B A : Nat)
    (hv : Admissible V v) (hc : Admissible C c)
    (hb : Admissible B b) (ha : Admissible A a)
    (hVC : nextWidth v V = C) (hCB : nextWidth c C = B)
    (hBA : nextWidth b B = A)
    (hvc : ∀ i, i < C → nextColumns v V i = c i)
    (hcb : ∀ i, i < B → nextColumns c C i = b i)
    (hba : ∀ i, i < A → nextColumns b B i = a i)
    (hW : 4 ≤ nextWidth a A)
    (h0 : nextColumns a A 0 = 10) (h1 : nextColumns a A 1 = 4)
    (h2 : nextColumns a A 2 = 18) (h3 : nextColumns a A 3 = 9) :
    ((FourIncomingReturn v c b a V C B A ∧
    a 4 = 9 ∧ b 4 = 9 ∧ c 4 = 14 ∧
    carry a 5 = 0 ∧ carry b 5 = 0 ∧ carry c 5 = 1 ∧
    carry a (A-5) = 1 ∧ carry b (B-5) = 1 ∧ carry c (C-5) = 0 ∧
    11 ≤ C ∧ 10 ≤ V ∧ OldestFourteenFifth v V) ∧
    SixthColumnSplit v c b a V C B A) ∧
    14 ≤ C ∧ 13 ≤ V ∧ C = V + 1 ∧ B = C ∧ A = C ∧
    nextWidth a A = C ∧ 14 ≤ nextWidth a A := by
  have hOld := four_incoming_ten_four_eighteen_nine_sixth_column_return
    v c b a V C B A hv hc hb ha hVC hCB hBA hvc hcb hba hW h0 h1 h2 h3
  have hRetained := hOld
  obtain ⟨hFifth, hSixth⟩ := hOld
  obtain ⟨hRaw, ha4, hb4, hc4, hal5, hbl5, hcl5,
      hah5, hbh5, hch5, hC11Bound, hV10Bound, hFifthOldest⟩ := hFifth
  obtain ⟨hBAeq, hCBeq, hClock, haProfile, hbProfile, hcProfile,
      hV8, hThird, hFourth⟩ := hRaw
  obtain ⟨hA4, hA9, haNG, ha0, ha1, ha2, ha3,
      hal1, hal2, hal3, hal4, hah1, hah2, hah3, hah4⟩ := haProfile
  obtain ⟨hB9, hbNG, hb0, hb1, hb2, hb3,
      hbl1, hbl2, hbl3, hbl4, hbh1, hbh2, hbh3, hbh4⟩ := hbProfile
  obtain ⟨hC9, hcNG, hc0, hc1, hc2, hc3,
      hcl1, hcl2, hcl3, hcl4, hch1, hch2, hch3, hch4⟩ := hcProfile
  obtain ⟨hV4, hC5, hVplus, hvG, hcNG', hc0', hc1', hcl1', hcl2',
      hch1', hch2', hv0, hvl1, hHead⟩ := hClock
  obtain ⟨hah6Bound, hbh6Bound, hch6Bound, hvh6Bound, hSplit⟩ := hSixth
  have hC14 : 14 ≤ C := by
    by_cases hC11 : C = 11
    · exfalso
      have hV10 : V = 10 := by omega
      rcases hSplit with
        ⟨hc5, hv4, hv5, hvl6, hvh5, hvh6, hcl6, hb5, hbl6, ha5, hal6⟩ |
        ⟨ha5, hb5, hc5, hal6, hbl6, hcl6, hah6, hbh6, hch6, hOldest⟩
      · have hMirror := hv.2.2.2.1 4 (by omega)
        have h45 : v 4 = v 5 := by
          simpa only [hV10, Nat.reduceSub] using hMirror
        omega
      · have hEven := hc.2.2.2.2 5 (by omega) (by omega)
        rw [hc5] at hEven
        omega
    · by_cases hC12 : C = 12
      · exfalso
        have hV11 : V = 11 := by omega
        rcases hSplit with
          ⟨hc5, hv4, hv5, hvl6, hvh5, hvh6, hcl6, hb5, hbl6, ha5, hal6⟩ |
          ⟨ha5, hb5, hc5, hal6, hbl6, hcl6, hah6, hbh6, hch6, hOldest⟩
        · have hEven := hv.2.2.2.2 5 (by omega) (by omega)
          rw [hv5] at hEven
          omega
        · have hZero : carry c 6 = 0 := by
            simpa only [hC12, Nat.reduceSub] using hch6
          omega
      · by_cases hC13 : C = 13
        · exfalso
          have hV12 : V = 12 := by omega
          have hB13 : B = 13 := by omega
          rcases hSplit with
            ⟨hc5, hv4, hv5, hvl6, hvh5, hvh6, hcl6, hb5, hbl6, ha5, hal6⟩ |
            ⟨ha5, hb5, hc5, hal6, hbl6, hcl6, hah6, hbh6, hch6, hOldest⟩
          · have hZero : carry v 6 = 0 := by
              simpa only [hV12, Nat.reduceSub] using hvh6
            omega
          · have hvc6 : nextColumns v 12 6 = c 6 := by
              simpa only [hV12] using hvc 6 (by omega)
            have hvGrow12 : carry v (2 * 6) = 1 := by
              simpa only [hV12] using hvG
            have hVcentre := even_center_overflow v 6 hvGrow12
            change nextColumns v 12 6 =
              2 * ((v 6 + carry v 6) % 10) at hVcentre
            have hMirror := hv.2.2.2.1 6 (by omega)
            have h65 : v 6 = v 5 := by
              simpa only [hV12, Nat.reduceSub] using hMirror
            rw [h65] at hVcentre
            have hc6 : c 6 = 0 := by
              rcases hOldest with ⟨hv5, hvl6, hvh5⟩ |
                ⟨hv4, hv5, hvl6, hvh5, hvh6⟩
              · rw [hv5, hvl6] at hVcentre
                omega
              · rw [hv5, hvl6] at hVcentre
                omega
            have hcNongrow13 : carry c (2 * 6 + 1) = 0 := by
              simpa only [hC13] using hcNG
            have hCcentre := odd_center_no_overflow c 6 hcNongrow13
            change nextColumns c 13 6 =
              2 * ((c 6 + carry c 6) % 10) at hCcentre
            have hcb6 : nextColumns c 13 6 = b 6 := by
              simpa only [hC13] using hcb 6 (by omega)
            rw [hc6, hcl6] at hCcentre
            have hb6 : b 6 = 2 := by omega
            have hbh7 : carry b 7 = 1 := by
              simpa only [hB13, Nat.reduceSub] using hbh6
            have hbStep : carry b 7 = (b 6 + carry b 6) / 10 := rfl
            rw [hb6, hbl6] at hbStep
            omega
        · omega
  have hV13 : 13 ≤ V := by omega
  have hBC : B = C := hCBeq.symm
  have hAC : A = C := by omega
  have hTarget : nextWidth a A = C := by
    simpa only [nextWidth, haNG, if_true] using hAC
  exact ⟨hRetained, hC14, hV13, hVplus.symm, hBC, hAC, hTarget, by omega⟩

#print axioms four_incoming_ten_four_eighteen_nine_sharp_widths

end P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSharpWidths
