import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSixthColumnReturn

/-!
SOURCE_ONLY_NATIVE_PENDING.

The sole added caller premise is V=13. The complete sixth-column result
is retained on the SAME four admissible rows and all three finite joins.
Actual symmetry, centre parity and the existing carry cuts determine the
listed centre shapes. The argument uses no coefficient census, residue
identity, actual196 orbit scan or occurrence assertion.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineWidthThirteenShape

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSixthColumnReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def WidthThirteenCenterShape (v : Nat → Nat) : Prop :=
  v 0 = 10 ∧ (v 1 = 4 ∨ v 1 = 13) ∧
  (v 2 = 5 ∨ v 2 = 14) ∧ (v 3 = 5 ∨ v 3 = 14) ∧
  v 6 = 2 * (v 6 / 2) ∧
  ((v 4 = 18 ∧ v 5 = 9 ∧ v 6 / 2 ≤ 4) ∨
   (v 4 = 9 ∧ v 3 = 5 ∧ v 5 = 0 ∧ (v 6 / 2 = 4 ∨ v 6 / 2 = 8)) ∨
   (v 4 = 18 ∧ v 5 = 0 ∧ (v 6 / 2 = 4 ∨ v 6 / 2 = 8)) ∨
   (v 4 = 18 ∧ v 5 = 9 ∧ v 6 / 2 = 8))

/-- The actual width14 centre cells with the retained low6/high8 cuts. -/
private theorem fourteen_middle_window
    (c b a : Nat → Nat)
    (hc : Admissible 14 c) (hb : Admissible 14 b) (ha : Admissible 14 a)
    (hcNG : carry c 14 = 0) (hbNG : carry b 14 = 0)
    (hcb6 : nextColumns c 14 6 = b 6)
    (hba6 : nextColumns b 14 6 = a 6)
    (hcl6 : carry c 6 = 1) (hbl6 : carry b 6 = 0)
    (hal6 : carry a 6 = 0)
    (hch8 : carry c 8 = 0) (hbh8 : carry b 8 = 1)
    (hah8 : carry a 8 = 1) :
    c 6 = 7 ∨ c 6 = 8 := by
  have hcSym := hc.2.2.2.1 7 (by decide)
  have hbSym := hb.2.2.2.1 7 (by decide)
  have haSym := ha.2.2.2.1 7 (by decide)
  change c 7 = c 6 at hcSym
  change b 7 = b 6 at hbSym
  change a 7 = a 6 at haSym
  have hc6b := hc.2.2.1 6 (by decide)
  have hb6b := hb.2.2.1 6 (by decide)
  have ha6b := ha.2.2.1 6 (by decide)
  have hc7b := carry_bounded c 14 hc.2.2.1 7 (by decide)
  have hb7b := carry_bounded b 14 hb.2.2.1 7 (by decide)
  have ha7b := carry_bounded a 14 ha.2.2.1 7 (by decide)
  have hc7eq : carry c 7 = (c 6 + carry c 6) / 10 := rfl
  have hb7eq : carry b 7 = (b 6 + carry b 6) / 10 := rfl
  have ha7eq : carry a 7 = (a 6 + carry a 6) / 10 := rfl
  have hc8eq : carry c 8 = (c 7 + carry c 7) / 10 := rfl
  have hb8eq : carry b 8 = (b 7 + carry b 7) / 10 := rfl
  have ha8eq : carry a 8 = (a 7 + carry a 7) / 10 := rfl
  rw [hcl6] at hc7eq
  rw [hbl6, Nat.add_zero] at hb7eq
  rw [hal6, Nat.add_zero] at ha7eq
  rw [hcSym, hch8] at hc8eq
  rw [hbSym, hbh8] at hb8eq
  rw [haSym, hah8] at ha8eq
  have hc7 : carry c 7 = 0 := by omega
  have hc6Upper : c 6 ≤ 8 := by omega
  have hb7 : carry b 7 = 1 := by omega
  have ha6Lower : 10 ≤ a 6 := by omega
  have hec := next_column_no_overflow c 14 6 (by decide) hc.2.2.2.1 hcNG
  have heb := next_column_no_overflow b 14 6 (by decide) hb.2.2.2.1 hbNG
  change nextColumns c 14 6 + 10 * (carry c 7 + carry c 8) =
    2 * c 6 + carry c 6 + carry c 7 at hec
  change nextColumns b 14 6 + 10 * (carry b 7 + carry b 8) =
    2 * b 6 + carry b 6 + carry b 7 at heb
  rw [hcb6, hc7, hch8, hcl6] at hec
  rw [hba6, hb7, hbh8, hbl6] at heb
  omega

/-- Growing emission at the actual oldest width13 centre. -/
private theorem thirteen_middle_emission
    (v : Nat → Nat) (hv : Admissible 13 v) (hG : carry v 13 = 1) :
    nextColumns v 13 6 =
      (v 6 + carry v 6) % 10 + (v 5 + carry v 7) % 10 := by
  have hd := folded_delay_update v 13 5 (by decide) hv.2.2.2.1
  change extended v 13 7 = (v 5 + carry v 7) % 10 at hd
  have he := folded_emission_overflow v 13 6 (by decide) hG
  change nextColumns v 13 6 = (v 6 + carry v 6) % 10 + extended v 13 7 at he
  rw [hd] at he
  exact he

theorem four_incoming_ten_four_eighteen_nine_width_thirteen_center_shape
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
    (h2 : nextColumns a A 2 = 18) (h3 : nextColumns a A 3 = 9)
    (hV : V = 13) :
    ((FourIncomingReturn v c b a V C B A ∧
    a 4 = 9 ∧ b 4 = 9 ∧ c 4 = 14 ∧
    carry a 5 = 0 ∧ carry b 5 = 0 ∧ carry c 5 = 1 ∧
    carry a (A-5) = 1 ∧ carry b (B-5) = 1 ∧ carry c (C-5) = 0 ∧
    11 ≤ C ∧ 10 ≤ V ∧ OldestFourteenFifth v V) ∧
    SixthColumnSplit v c b a V C B A) ∧
    C = 14 ∧ B = 14 ∧ A = 14 ∧ WidthThirteenCenterShape v := by
  have hAll := four_incoming_ten_four_eighteen_nine_sixth_column_return
    v c b a V C B A hv hc hb ha hVC hCB hBA hvc hcb hba hW h0 h1 h2 h3
  have hRetained := hAll
  obtain ⟨hOld, hSplit⟩ := hAll
  obtain ⟨hRaw, ha4, hb4, hc4, hal5, hbl5, hcl5,
    hah5, hbh5, hch5, hC11, hV10, hFifth⟩ := hOld
  obtain ⟨hBA', hCB', hClock, haProfile, hbProfile, hcProfile,
    hV8, hThird, hFourth⟩ := hRaw
  obtain ⟨hV4, hC5, hVplus, hvG, hcNG, hc0, hc1, hcl1, hcl2,
    hch1, hch2, hv0, hvl1, hHead⟩ := hClock
  have hC14 : C = 14 := by omega
  have hB14 : B = 14 := by omega
  have hA14 : A = 14 := by omega
  have hv13 : Admissible 13 v := by simpa only [hV] using hv
  have hc14 : Admissible 14 c := by simpa only [hC14] using hc
  have hb14 : Admissible 14 b := by simpa only [hB14] using hb
  have ha14 : Admissible 14 a := by simpa only [hA14] using ha
  have hvG13 : carry v 13 = 1 := by simpa only [hV] using hvG
  have hcNG14 : carry c 14 = 0 := by simpa only [hC14] using hcNG
  have hbNG14 : carry b 14 = 0 := by
    have h := hbProfile.2.1
    simpa only [hB14] using h
  have hHeadValues : v 1 = 4 ∨ v 1 = 13 := by
    rcases hHead with ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hThirdValues : v 2 = 5 ∨ v 2 = 14 := by
    rcases hThird with ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hFourthValues : v 3 = 5 ∨ v 3 = 14 := by
    rcases hFourth with ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact Or.inl h
    · exact Or.inr h
  have hEven : v 6 % 2 = 0 :=
    hv13.2.2.2.2 6 (by decide) (by decide)
  have hTwice : v 6 = 2 * (v 6 / 2) := by omega
  have hv6Bound : v 6 ≤ 18 := hv13.2.2.1 6 (by decide)
  have hShape : WidthThirteenCenterShape v := by
    refine ⟨hv0, hHeadValues, hThirdValues, hFourthValues, hTwice, ?_⟩
    obtain ⟨hah6Bound, hbh6Bound, hch6Bound, hvh6Bound, hCases⟩ := hSplit
    rcases hCases with hEight | hNine
    · obtain ⟨hc5, hv4, hv5, hvl6, hvh5, hvh6,
        hcl6, hb5, hbl6, ha5, hal6⟩ := hEight
      have hv7 : carry v 7 = 0 := by
        simpa only [hV, Nat.reduceSub] using hvh6
      have hv7eq : carry v 7 = (v 6 + carry v 6) / 10 := rfl
      rw [hv7, hvl6] at hv7eq
      have hz4 : v 6 / 2 ≤ 4 := by omega
      exact Or.inl ⟨hv4, hv5, hz4⟩
    · obtain ⟨ha5, hb5, hc5, hal6, hbl6, hcl6,
        hah6, hbh6, hch6, hOldest⟩ := hNine
      have hch8 : carry c 8 = 0 := by
        simpa only [hC14, Nat.reduceSub] using hch6
      have hbh8 : carry b 8 = 1 := by
        simpa only [hB14, Nat.reduceSub] using hbh6
      have hah8 : carry a 8 = 1 := by
        simpa only [hA14, Nat.reduceSub] using hah6
      have hcb6 : nextColumns c 14 6 = b 6 := by
        simpa only [hC14] using hcb 6 (by omega)
      have hba6 : nextColumns b 14 6 = a 6 := by
        simpa only [hB14] using hba 6 (by omega)
      have hMiddle : c 6 = 7 ∨ c 6 = 8 :=
        fourteen_middle_window c b a hc14 hb14 ha14 hcNG14 hbNG14
          hcb6 hba6 hcl6 hbl6 hal6 hch8 hbh8 hah8
      have hvc6 : nextColumns v 13 6 = c 6 := by
        simpa only [hV] using hvc 6 (by omega)
      have he6 := thirteen_middle_emission v hv13 hvG13
      rw [hvc6] at he6
      rcases hOldest with ⟨hv5, hvl6, hvh5⟩ |
        ⟨hv4, hv5, hvl6, hvh5, hvh6⟩
      · have hv7eq : carry v 7 = (v 6 + carry v 6) / 10 := rfl
        rw [hvl6, Nat.add_zero] at hv7eq
        rw [hv5, hvl6, hv7eq] at he6
        simp only [Nat.add_zero, Nat.zero_add] at he6
        have hQuotientBound : v 6 / 10 < 10 := by omega
        rw [Nat.mod_eq_of_lt hQuotientBound] at he6
        have hz : v 6 / 2 = 4 ∨ v 6 / 2 = 8 := by
          rcases hMiddle with hSeven | hEight
          · omega
          · omega
        rcases hFifth with ⟨hv3, hvl4, hv4, hvl5, hvh4, hvh5'⟩ |
          ⟨hv4, hvl5, hvh4⟩
        · exact Or.inr (Or.inl ⟨hv4, hv3, hv5, hz⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨hv4, hv5, hz⟩))
      · have hv7 : carry v 7 = 1 := by
          simpa only [hV, Nat.reduceSub] using hvh6
        have hv7eq : carry v 7 = (v 6 + carry v 6) / 10 := rfl
        rw [hv7, hvl6] at hv7eq
        rw [hv5, hvl6, hv7] at he6
        change c 6 = (v 6 + 1) % 10 at he6
        have hz8 : v 6 / 2 = 8 := by
          rcases hMiddle with hSeven | hEight
          · omega
          · omega
        exact Or.inr (Or.inr (Or.inr ⟨hv4, hv5, hz8⟩))
  exact ⟨hRetained, hC14, hB14, hA14, hShape⟩

#print axioms four_incoming_ten_four_eighteen_nine_width_thirteen_center_shape

end P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineWidthThirteenShape
