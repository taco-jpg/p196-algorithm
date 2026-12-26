import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn

/-!
SOURCE_ONLY_NATIVE_PENDING.

The complete fifth-column return is retained on the SAME four rows.
At index5 the third row has coefficient8 or9. The coefficient8 arm
keeps the two actual reflected carry parameters in b5 and a5; the
coefficient9 arm keeps both correlated oldest states. No independent
realizability, inductive exclusion or actual196 occurrence is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSixthColumnReturn

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def OldestSixthNine (v : Nat → Nat) (V : Nat) : Prop :=
  (v 5 = 0 ∧ carry v 6 = 0 ∧ carry v (V-5) = 0) ∨
  (v 4 = 18 ∧ v 5 = 9 ∧ carry v 6 = 1 ∧
    carry v (V-5) = 1 ∧ carry v (V-6) = 1)

def SixthColumnSplit (v c b a : Nat → Nat) (V C B A : Nat) : Prop :=
  carry a (A-6) ≤ 1 ∧ carry b (B-6) ≤ 1 ∧
  carry c (C-6) ≤ 1 ∧ carry v (V-6) ≤ 1 ∧
  ((c 5 = 8 ∧ v 4 = 18 ∧ v 5 = 9 ∧ carry v 6 = 1 ∧
      carry v (V-5) = 0 ∧ carry v (V-6) = 0 ∧
      carry c 6 = 0 ∧ b 5 = 17 + carry c (C-6) ∧ carry b 6 = 1 ∧
      a 5 = 14 + 2 * carry c (C-6) + carry b (B-6) ∧ carry a 6 = 1) ∨
   (a 5 = 9 ∧ b 5 = 9 ∧ c 5 = 9 ∧
      carry a 6 = 0 ∧ carry b 6 = 0 ∧ carry c 6 = 1 ∧
      carry a (A-6) = 1 ∧ carry b (B-6) = 1 ∧ carry c (C-6) = 0 ∧
      OldestSixthNine v V))

private theorem late_column_facts
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    q i ≤ 18 ∧ carry q i ≤ 1 ∧ carry q (i+1) ≤ 1 ∧
    carry q (L-(i+1)) ≤ 1 ∧
    carry q (i+1) = (q i + carry q i) / 10 ∧
    (q i + carry q (L-(i+1))) / 10 = carry q (L-i) := by
  have hindex : L-1-i = L-(i+1) := by omega
  refine ⟨hq.2.2.1 i hi,
    carry_bounded q L hq.2.2.1 i (by omega),
    carry_bounded q L hq.2.2.1 (i+1) (by omega),
    carry_bounded q L hq.2.2.1 (L-(i+1)) (by omega), rfl, ?_⟩
  simpa only [hindex] using
    (folded_carry_transition q L i hi hq.2.2.2.1).2.symm

private theorem growing_sixth_emission
    (v : Nat → Nat) (V : Nat) (hv : Admissible V v)
    (hV : 6 ≤ V) (hG : carry v V = 1) :
    nextColumns v V 5 =
      (v 5 + carry v 5) % 10 + (v 4 + carry v (V-5)) % 10 := by
  have hd4 := folded_delay_update v V 4 (by omega) hv.2.2.2.1
  change extended v V (V-5) = (v 4 + carry v (V-1-4)) % 10 at hd4
  have hi4 : V-1-4 = V-5 := by omega
  rw [hi4] at hd4
  have he5 := folded_emission_overflow v V 5 (by omega) hG
  rw [hd4] at he5
  exact he5

private theorem oldest_sixth_correlations
    (v : Nat → Nat) (V : Nat) (hv : Admissible V v)
    (hV : 6 ≤ V) (hG : carry v V = 1)
    (hFifth : OldestFourteenFifth v V)
    (hUpper : nextColumns v V 5 ≤ 9) :
    (nextColumns v V 5 = 8 ∧ v 4 = 18 ∧ v 5 = 9 ∧ carry v 6 = 1 ∧
      carry v (V-5) = 0 ∧ carry v (V-6) = 0) ∨
    (nextColumns v V 5 = 9 ∧ OldestSixthNine v V) := by
  obtain ⟨hb5, hl5b, hl6b, hr6b, hl6eq, ht5⟩ :=
    late_column_facts v V 5 hv (by omega)
  change carry v 6 = (v 5 + carry v 5) / 10 at hl6eq
  change (v 5 + carry v (V-6)) / 10 = carry v (V-5) at ht5
  change carry v (V-6) ≤ 1 at hr6b
  have hr5b := carry_bounded v V hv.2.2.1 (V-5) (by omega)
  have hrs : carry v (V-5) = 0 ∨ carry v (V-5) = 1 := by omega
  have he5 := growing_sixth_emission v V hv hV hG
  rcases hFifth with ⟨hv3, hl4, hv4, hl5, hr4, hr5⟩ | ⟨hv4, hl5, hr4⟩
  · rw [hv4, hl5, hr5] at he5
    rw [hl5] at hl6eq
    rw [hr5] at ht5
    have hv5 : v 5 = 0 := by omega
    have hout : nextColumns v V 5 = 9 := by omega
    rw [hv5] at hl6eq
    exact Or.inr ⟨hout, Or.inl ⟨hv5, by omega, hr5⟩⟩
  · rw [hv4, hl5] at he5
    rw [hl5] at hl6eq
    rcases hrs with hr5 | hr5
    · rw [hr5] at he5 ht5
      have hv5Cases : v 5 = 0 ∨ v 5 = 9 := by omega
      rcases hv5Cases with hv5 | hv5
      · rw [hv5] at he5 hl6eq
        exact Or.inr ⟨by omega, Or.inl ⟨hv5, by omega, hr5⟩⟩
      · rw [hv5] at he5 hl6eq ht5
        exact Or.inl ⟨by omega, hv4, hv5, by omega, hr5, by omega⟩
    · rw [hr5] at he5 ht5
      have hv5 : v 5 = 9 := by omega
      rw [hv5] at he5 hl6eq ht5
      exact Or.inr ⟨by omega, Or.inr ⟨hv4, hv5, by omega, hr5, by omega⟩⟩

theorem four_incoming_ten_four_eighteen_nine_sixth_column_return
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
    (FourIncomingReturn v c b a V C B A ∧
    a 4 = 9 ∧ b 4 = 9 ∧ c 4 = 14 ∧
    carry a 5 = 0 ∧ carry b 5 = 0 ∧ carry c 5 = 1 ∧
    carry a (A-5) = 1 ∧ carry b (B-5) = 1 ∧ carry c (C-5) = 0 ∧
    11 ≤ C ∧ 10 ≤ V ∧ OldestFourteenFifth v V) ∧
    SixthColumnSplit v c b a V C B A := by
  have hOld := four_incoming_ten_four_eighteen_nine_fifth_column_return
    v c b a V C B A hv hc hb ha hVC hCB hBA hvc hcb hba hW h0 h1 h2 h3
  have hRetained := hOld
  obtain ⟨hRaw, ha4, hb4, hc4, hal5, hbl5, hcl5,
      hah5, hbh5, hch5, hC11, hV10, hFifth⟩ := hOld
  obtain ⟨hBA', hCB', hClock, haProfile, hbProfile, hcProfile,
      hV8, hThird, hFourth⟩ := hRaw
  obtain ⟨hA4, hA9, haNG, ha0, ha1, ha2, ha3,
      hal1, hal2, hal3, hal4, hah1, hah2, hah3, hah4⟩ := haProfile
  obtain ⟨hB9, hbNG, hb0, hb1, hb2, hb3,
      hbl1, hbl2, hbl3, hbl4, hbh1, hbh2, hbh3, hbh4⟩ := hbProfile
  obtain ⟨hC9, hcNG, hc0, hc1, hc2, hc3,
      hcl1, hcl2, hcl3, hcl4, hch1, hch2, hch3, hch4⟩ := hcProfile
  obtain ⟨hV4, hC5, hVplus, hvG, hcNG', hc0', hc1', hcl1', hcl2',
      hch1', hch2', hv0, hvl1, hHead⟩ := hClock
  have hvc5 := hvc 5 (by omega)
  have hcb5 := hcb 5 (by omega)
  have hba5 := hba 5 (by omega)
  obtain ⟨ab5, al5b, al6b, ah6b, hal6eq, aht5⟩ :=
    late_column_facts a A 5 ha (by omega)
  obtain ⟨bb5, bl5b, bl6b, bh6b, hbl6eq, bht5⟩ :=
    late_column_facts b B 5 hb (by omega)
  obtain ⟨cb5, cl5b, cl6b, ch6b, hcl6eq, cht5⟩ :=
    late_column_facts c C 5 hc (by omega)
  change carry a 6 = (a 5 + carry a 5) / 10 at hal6eq
  change carry b 6 = (b 5 + carry b 5) / 10 at hbl6eq
  change carry c 6 = (c 5 + carry c 5) / 10 at hcl6eq
  change carry a (A-6) ≤ 1 at ah6b
  change carry b (B-6) ≤ 1 at bh6b
  change carry c (C-6) ≤ 1 at ch6b
  change (a 5 + carry a (A-6)) / 10 = carry a (A-5) at aht5
  change (b 5 + carry b (B-6)) / 10 = carry b (B-5) at bht5
  change (c 5 + carry c (C-6)) / 10 = carry c (C-5) at cht5
  rw [hal5, Nat.add_zero] at hal6eq
  rw [hbl5, Nat.add_zero] at hbl6eq
  rw [hcl5] at hcl6eq
  rw [hah5] at aht5
  rw [hbh5] at bht5
  rw [hch5] at cht5
  have hc5Upper : c 5 ≤ 9 := by omega
  have hUpper : nextColumns v V 5 ≤ 9 := by
    rw [hvc5]
    exact hc5Upper
  have hNext := oldest_sixth_correlations v V hv (by omega) hvG hFifth hUpper
  have vh6b := carry_bounded v V hv.2.2.1 (V-6) (by omega)
  have bIndex : B-1-5 = B-6 := by omega
  have cIndex : C-1-5 = C-6 := by omega
  have be5 := next_column_no_overflow b B 5 (by omega) hb.2.2.2.1 hbNG
  have ce5 := next_column_no_overflow c C 5 (by omega) hc.2.2.2.1 hcNG
  change nextColumns b B 5 + 10*(carry b 6 + carry b (B-5)) =
    2*b 5 + carry b 5 + carry b (B-1-5) at be5
  change nextColumns c C 5 + 10*(carry c 6 + carry c (C-5)) =
    2*c 5 + carry c 5 + carry c (C-1-5) at ce5
  rw [hba5, hbh5, hbl5, bIndex, Nat.add_zero] at be5
  rw [hcb5, hch5, hcl5, cIndex, Nat.add_zero] at ce5
  have hSplit : SixthColumnSplit v c b a V C B A := by
    refine ⟨ah6b, bh6b, ch6b, vh6b, ?_⟩
    rcases hNext with ⟨hout8, hv4, hv5, hvl6, hvh5, hvh6⟩ | ⟨hout9, hOldest⟩
    · have hc5 : c 5 = 8 := hvc5.symm.trans hout8
      rw [hc5] at hcl6eq ce5
      have hcl6 : carry c 6 = 0 := by omega
      rw [hcl6] at ce5
      have hb5 : b 5 = 17 + carry c (C-6) := by omega
      rw [hb5] at hbl6eq be5
      have hbl6 : carry b 6 = 1 := by omega
      rw [hbl6] at be5
      have ha5 : a 5 = 14 + 2 * carry c (C-6) + carry b (B-6) := by omega
      rw [ha5] at hal6eq
      have hal6 : carry a 6 = 1 := by omega
      exact Or.inl ⟨hc5, hv4, hv5, hvl6, hvh5, hvh6,
        hcl6, hb5, hbl6, ha5, hal6⟩
    · have hc5 : c 5 = 9 := hvc5.symm.trans hout9
      rw [hc5] at hcl6eq cht5 ce5
      have hcl6 : carry c 6 = 1 := by omega
      have hch6 : carry c (C-6) = 0 := by omega
      rw [hcl6, hch6] at ce5
      have hb5 : b 5 = 9 := by omega
      rw [hb5] at hbl6eq bht5 be5
      have hbl6 : carry b 6 = 0 := by omega
      have hbh6 : carry b (B-6) = 1 := by omega
      rw [hbl6, hbh6] at be5
      have ha5 : a 5 = 9 := by omega
      rw [ha5] at hal6eq aht5
      have hal6 : carry a 6 = 0 := by omega
      have hah6 : carry a (A-6) = 1 := by omega
      exact Or.inr ⟨ha5, hb5, hc5, hal6, hbl6, hcl6, hah6, hbh6, hch6, hOldest⟩
  exact ⟨hRetained, hSplit⟩

#print axioms four_incoming_ten_four_eighteen_nine_sixth_column_return

end P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineSixthColumnReturn
