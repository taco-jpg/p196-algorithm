import P196.Foundations.LychrelDigitSums
import P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn

/-!
SOURCE_ONLY_NATIVE_PENDING.

This addendum retains the entire public four-incoming return on the SAME
v,c,b,a rows and joins. Its fifth-column conclusions use the actual three
nongrowing cells and the delayed growing emission at index4. No new caller
width, clock, age or existence assumption is introduced.

The local carry identity is copied exactly from the raw return. The oldest
fourteen-emission argument is the index-shifted ordinary algebra of
592998463bf78db2cf24dadb191c16ffbb95f2d3.growing_fourteen_fourth.
No imported private constant or finite census is used. The last reflected
cut remains unrestricted in the coefficient18 arm.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def OldestFourteenFifth (v : Nat → Nat) (V : Nat) : Prop :=
  (v 3 = 5 ∧ carry v 4 = 0 ∧ v 4 = 9 ∧ carry v 5 = 0 ∧
    carry v (V-4) = 0 ∧ carry v (V-5) = 0) ∨
  (v 4 = 18 ∧ carry v 5 = 1 ∧ carry v (V-4) = 1)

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

private theorem growing_fifth_emission
    (v : Nat → Nat) (V : Nat) (hv : Admissible V v)
    (hV : 5 ≤ V) (hG : carry v V = 1) :
    nextColumns v V 4 =
      (v 4 + carry v 4) % 10 + (v 3 + carry v (V-4)) % 10 := by
  have hd3 := folded_delay_update v V 3 (by omega) hv.2.2.2.1
  change extended v V (V-4) = (v 3 + carry v (V-1-3)) % 10 at hd3
  have hi3 : V-1-3 = V-4 := by omega
  rw [hi3] at hd3
  have he4 := folded_emission_overflow v V 4 (by omega) hG
  rw [hd3] at he4
  exact he4

private theorem growing_fifth_le_fifteen
    (v : Nat → Nat) (V : Nat) (hv : Admissible V v)
    (hV : 5 ≤ V) (hG : carry v V = 1)
    (hfourth : OldestSplitFourth v V 5 14) :
    nextColumns v V 4 ≤ 15 := by
  have he4 := growing_fifth_emission v V hv hV hG
  have hr4b := carry_bounded v V hv.2.2.1 (V-4) (by omega)
  have hm := Nat.mod_lt (v 4 + carry v 4) (by decide : 0 < 10)
  rcases hfourth with ⟨hv3, hl4, hr3⟩ | ⟨hv3, hl4, hr3⟩
  · rw [hv3] at he4
    omega
  · rw [hv3] at he4
    omega

/-- A symbolic consequence of the three actual quotient/linear cells. -/
private theorem coupled_fifth_cells
    (a b c al bl cl ah bh ch : Nat)
    (hc15 : c ≤ 15) (hah : ah ≤ 1) (hbh : bh ≤ 1) (hch : ch ≤ 1)
    (haq : (a+ah) / 10 = 1)
    (hbq : (b+bh) / 10 = 1)
    (hcq : (c+ch) / 10 = 1)
    (hal : al = a / 10) (hbl : bl = b / 10)
    (hcl : cl = (c+1) / 10)
    (hba : a + 10*(bl+1) = 2*b + bh)
    (hcb : b + 10*(cl+1) = 2*c + 1 + ch) :
    a = 9 ∧ b = 9 ∧ c = 14 ∧ al = 0 ∧ bl = 0 ∧ cl = 1 ∧
      ah = 1 ∧ bh = 1 ∧ ch = 0 := by
  have ha9 : 9 ≤ a := by omega
  have hb9 : 9 ≤ b := by omega
  have hc9 : 9 ≤ c := by omega
  have hcl1 : cl = 1 := by omega
  rw [hcl1] at hcb
  have hb12 : b ≤ 12 := by omega
  have hbLt : b < 10 := by
    by_cases h : b < 10
    · exact h
    · have hbl1 : bl = 1 := by omega
      rw [hbl1] at hba
      omega
  have hbEq : b = 9 := by omega
  rw [hbEq] at hbl hbq hba hcb
  have hbl0 : bl = 0 := by omega
  rw [hbl0] at hba
  have haEq : a = 9 := by omega
  have hbh1 : bh = 1 := by omega
  have hcEq : c = 14 := by omega
  have hch0 : ch = 0 := by omega
  have hah1 : ah = 1 := by omega
  have hal0 : al = 0 := by omega
  exact ⟨haEq, hbEq, hcEq, hal0, hbl0, hcl1, hah1, hbh1, hch0⟩

private theorem growing_fourteen_fifth
    (v : Nat → Nat) (V : Nat) (hv : Admissible V v)
    (hV : 5 ≤ V) (hG : carry v V = 1)
    (hfourth : OldestSplitFourth v V 5 14)
    (h4 : nextColumns v V 4 = 14) :
    OldestFourteenFifth v V := by
  obtain ⟨hb4, hl4b, hl5b, hr5b, hl5eq, ht4⟩ :=
    late_column_facts v V 4 hv (by omega)
  change carry v 5 = (v 4 + carry v 4) / 10 at hl5eq
  change (v 4 + carry v (V-5)) / 10 = carry v (V-4) at ht4
  change carry v (V-5) ≤ 1 at hr5b
  have hr4b := carry_bounded v V hv.2.2.1 (V-4) (by omega)
  have hrs : carry v (V-4) = 0 ∨ carry v (V-4) = 1 := by omega
  have he4 := growing_fifth_emission v V hv hV hG
  rw [h4] at he4
  rcases hfourth with ⟨hv3, hl4, hr3⟩ | ⟨hv3, hl4, hr3⟩
  · rw [hv3, hl4] at he4
    rw [hl4] at hl5eq
    rcases hrs with hr4 | hr4
    · rw [hr4] at he4 ht4
      have hv4 : v 4 = 9 := by omega
      rw [hv4] at hl5eq ht4
      exact Or.inl ⟨hv3, hl4, hv4, by omega, hr4, by omega⟩
    · rw [hr4] at he4 ht4
      have hv4 : v 4 = 18 := by omega
      rw [hv4] at hl5eq
      exact Or.inr ⟨hv4, by omega, hr4⟩
  · rw [hv3, hl4] at he4
    rw [hl4] at hl5eq
    rcases hrs with hr4 | hr4
    · rw [hr4] at he4
      omega
    · rw [hr4] at he4 ht4
      have hv4 : v 4 = 18 := by omega
      rw [hv4] at hl5eq
      exact Or.inr ⟨hv4, by omega, hr4⟩

theorem four_incoming_ten_four_eighteen_nine_fifth_column_return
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
    FourIncomingReturn v c b a V C B A ∧
    a 4 = 9 ∧ b 4 = 9 ∧ c 4 = 14 ∧
    carry a 5 = 0 ∧ carry b 5 = 0 ∧ carry c 5 = 1 ∧
    carry a (A-5) = 1 ∧ carry b (B-5) = 1 ∧ carry c (C-5) = 0 ∧
    11 ≤ C ∧ 10 ≤ V ∧ OldestFourteenFifth v V := by
  have hOld := four_incoming_ten_four_eighteen_nine_return
    v c b a V C B A hv hc hb ha hVC hCB hBA hvc hcb hba hW h0 h1 h2 h3
  have hRetained := hOld
  obtain ⟨hBA', hCB', hClock, haProfile, hbProfile, hcProfile,
      hV8, hThird, hFourth⟩ := hOld
  obtain ⟨hA4, hA9, haNG, ha0, ha1, ha2, ha3,
      hal1, hal2, hal3, hal4, hah1, hah2, hah3, hah4⟩ := haProfile
  obtain ⟨hB9, hbNG, hb0, hb1, hb2, hb3,
      hbl1, hbl2, hbl3, hbl4, hbh1, hbh2, hbh3, hbh4⟩ := hbProfile
  obtain ⟨hC9, hcNG, hc0, hc1, hc2, hc3,
      hcl1, hcl2, hcl3, hcl4, hch1, hch2, hch3, hch4⟩ := hcProfile
  obtain ⟨hV4, hC5, hVplus, hvG, hcNG', hc0', hc1', hcl1', hcl2',
      hch1', hch2', hv0, hvl1, hHead⟩ := hClock
  have hvc4 := hvc 4 (by omega)
  have hcb4 := hcb 4 (by omega)
  have hba4 := hba 4 (by omega)
  have hc4Bound : c 4 ≤ 15 := by
    have hBound := growing_fifth_le_fifteen v V hv (by omega) hvG hFourth
    rw [hvc4] at hBound
    exact hBound
  obtain ⟨ab4, al4b, al5b, ah5b, hal5eq, aht4⟩ :=
    late_column_facts a A 4 ha (by omega)
  obtain ⟨bb4, bl4b, bl5b, bh5b, hbl5eq, bht4⟩ :=
    late_column_facts b B 4 hb (by omega)
  obtain ⟨cb4, cl4b, cl5b, ch5b, hcl5eq, cht4⟩ :=
    late_column_facts c C 4 hc (by omega)
  change carry a 5 = (a 4 + carry a 4) / 10 at hal5eq
  change carry b 5 = (b 4 + carry b 4) / 10 at hbl5eq
  change carry c 5 = (c 4 + carry c 4) / 10 at hcl5eq
  change carry a (A-5) ≤ 1 at ah5b
  change carry b (B-5) ≤ 1 at bh5b
  change carry c (C-5) ≤ 1 at ch5b
  change (a 4 + carry a (A-5)) / 10 = carry a (A-4) at aht4
  change (b 4 + carry b (B-5)) / 10 = carry b (B-4) at bht4
  change (c 4 + carry c (C-5)) / 10 = carry c (C-4) at cht4
  rw [hal4, Nat.add_zero] at hal5eq
  rw [hbl4, Nat.add_zero] at hbl5eq
  rw [hcl4] at hcl5eq
  rw [hah4] at aht4
  rw [hbh4] at bht4
  rw [hch4] at cht4
  have bIndex : B-1-4 = B-5 := by omega
  have cIndex : C-1-4 = C-5 := by omega
  have be4 := next_column_no_overflow b B 4 (by omega) hb.2.2.2.1 hbNG
  have ce4 := next_column_no_overflow c C 4 (by omega) hc.2.2.2.1 hcNG
  change nextColumns b B 4 + 10*(carry b 5 + carry b (B-4)) =
    2*b 4 + carry b 4 + carry b (B-1-4) at be4
  change nextColumns c C 4 + 10*(carry c 5 + carry c (C-4)) =
    2*c 4 + carry c 4 + carry c (C-1-4) at ce4
  rw [hba4, hbh4, hbl4, bIndex, Nat.add_zero] at be4
  rw [hcb4, hch4, hcl4, cIndex] at ce4
  obtain ⟨ha4, hb4, hc4, hal5, hbl5, hcl5, hah5, hbh5, hch5⟩ :=
    coupled_fifth_cells (a 4) (b 4) (c 4)
      (carry a 5) (carry b 5) (carry c 5)
      (carry a (A-5)) (carry b (B-5)) (carry c (C-5))
      hc4Bound ah5b bh5b ch5b aht4 bht4 cht4
      hal5eq hbl5eq hcl5eq be4 ce4
  have hC11 : 11 ≤ C := by
    by_cases h9 : C = 9
    · have hz : carry c 4 = 0 := by
        simpa only [h9, Nat.reduceSub] using hch5
      omega
    · by_cases h10 : C = 10
      · have hz : carry c 5 = 0 := by
          simpa only [h10, Nat.reduceSub] using hch5
        omega
      · omega
  have hV10 : 10 ≤ V := by omega
  have hFifth : OldestFourteenFifth v V :=
    growing_fourteen_fifth v V hv (by omega) hvG hFourth (hvc4.trans hc4)
  exact ⟨hRetained, ha4, hb4, hc4, hal5, hbl5, hcl5,
    hah5, hbh5, hch5, hC11, hV10, hFifth⟩

#print axioms four_incoming_ten_four_eighteen_nine_fifth_column_return

end P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFifthColumnReturn
