import P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile
import P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth
import P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
import P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth

/-!
SOURCE_ONLY_NATIVE_PENDING.

A necessary four-incoming return into paired10/4/18/9, preserving the SAME
v,c,b,a rows, widths and all three full finite joins. The exact chain is
a=5/2/9/4, b=2/11/9/1, c=1/5/9/10. The oldest row grows and retains its
paired low/reflected cuts. No prefix occurrence or realization is asserted.

The three oldest-profile definitions and six local identity/helper proofs
reuse the corresponding source blocks of592998463bf78db2cf24dadb191c16ffbb95f2d3.
Literal numeral indices are made explicit at the local quotient interfaces.
The accepted five/two exclusion and existing public2114/211 clock results
are applied directly.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineIncomingProfile
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenFourIncomingFourth
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock
open P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def OldestHead (v : Nat → Nat) (V : Nat) : Prop :=
  (v 1 = 4 ∧ carry v 2 = 0 ∧ carry v (V-1) = 0) ∨
  (v 1 = 13 ∧ carry v 2 = 1 ∧ carry v (V-1) = 1)

def OldestNineThird (v : Nat → Nat) (V : Nat) : Prop :=
  (v 2 = 5 ∧ carry v 3 = 0 ∧ carry v (V-2) = 0) ∨
  (v 2 = 14 ∧ carry v 3 = 1 ∧ carry v (V-2) = 1)

/-- The last reflected cut V-4 is free in these branches. -/
def OldestSplitFourth (v : Nat → Nat) (V lo hi : Nat) : Prop :=
  (v 3 = lo ∧ carry v 4 = 0 ∧ carry v (V-3) = 0) ∨
  (v 3 = hi ∧ carry v 4 = 1 ∧ carry v (V-3) = 1)


def NearestProfile (a : Nat → Nat) (A : Nat) : Prop :=
  4 ≤ A ∧ 9 ≤ A ∧ carry a A = 0 ∧
  a 0 = 5 ∧ a 1 = 2 ∧ a 2 = 9 ∧ a 3 = 4 ∧
  carry a 1 = 0 ∧ carry a 2 = 0 ∧ carry a 3 = 0 ∧ carry a 4 = 0 ∧
  carry a (A-1) = 0 ∧ carry a (A-2) = 0 ∧
  carry a (A-3) = 0 ∧ carry a (A-4) = 1

def SecondProfile (b : Nat → Nat) (B : Nat) : Prop :=
  9 ≤ B ∧ carry b B = 0 ∧
  b 0 = 2 ∧ b 1 = 11 ∧ b 2 = 9 ∧ b 3 = 1 ∧
  carry b 1 = 0 ∧ carry b 2 = 1 ∧ carry b 3 = 1 ∧ carry b 4 = 0 ∧
  carry b (B-1) = 1 ∧ carry b (B-2) = 0 ∧
  carry b (B-3) = 0 ∧ carry b (B-4) = 1

def ThirdProfile (c : Nat → Nat) (C : Nat) : Prop :=
  9 ≤ C ∧ carry c C = 0 ∧
  c 0 = 1 ∧ c 1 = 5 ∧ c 2 = 9 ∧ c 3 = 10 ∧
  carry c 1 = 0 ∧ carry c 2 = 0 ∧ carry c 3 = 0 ∧ carry c 4 = 1 ∧
  carry c (C-1) = 0 ∧ carry c (C-2) = 1 ∧
  carry c (C-3) = 1 ∧ carry c (C-4) = 1

/-- The common clock preserves the full oldest head and both exact widths. -/
def FourIncomingReturn (v c b a : Nat → Nat) (V C B A : Nat) : Prop :=
  B = A ∧ C = B ∧ TwoElevenIncomingClockProfile v c V C ∧
  NearestProfile a A ∧ SecondProfile b B ∧ ThirdProfile c C ∧
  8 ≤ V ∧ OldestNineThird v V ∧ OldestSplitFourth v V 5 14

/-- Foundation identities with explicit bounds for both actual low cuts. -/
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

private theorem late_nongrowing_cell
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hNG : carry q L = 0) :
    q i ≤ 18 ∧ carry q i ≤ 1 ∧ carry q (i+1) ≤ 1 ∧
    carry q (L-(i+1)) ≤ 1 ∧
    carry q (i+1) = (q i + carry q i) / 10 ∧
    (q i + carry q (L-(i+1))) / 10 = carry q (L-i) ∧
    (q i + carry q i) % 10 + (q i + carry q (L-(i+1))) % 10 =
      nextColumns q L i := by
  obtain ⟨hb, hl, hn, hr, heq, ht⟩ := late_column_facts q L i hq hi
  have hindex : L-1-i = L-(i+1) := by omega
  refine ⟨hb, hl, hn, hr, heq, ht, ?_⟩
  simpa only [hindex] using
    (folded_emission_no_overflow q L i hi hq.2.2.2.1 hNG).symm

private theorem growing_late_emissions
    (v : Nat → Nat) (V : Nat) (hv : Admissible V v)
    (hV : 4 ≤ V) (hG : carry v V = 1) :
    nextColumns v V 2 =
      (v 2 + carry v 2) % 10 + (v 1 + carry v (V-2)) % 10 ∧
    nextColumns v V 3 =
      (v 3 + carry v 3) % 10 + (v 2 + carry v (V-3)) % 10 := by
  have hd1 := folded_delay_update v V 1 (by omega) hv.2.2.2.1
  have hd2 := folded_delay_update v V 2 (by omega) hv.2.2.2.1
  have hi1 : V-1-1 = V-2 := by omega
  have hi2 : V-1-2 = V-3 := by omega
  have he2 := folded_emission_overflow v V 2 (by omega) hG
  have he3 := folded_emission_overflow v V 3 (by omega) hG
  rw [hi1] at hd1
  rw [hi2] at hd2
  rw [hd1] at he2
  rw [hd2] at he3
  exact ⟨he2, he3⟩

private theorem growing_nine_third
    (v : Nat → Nat) (V : Nat) (hv : Admissible V v)
    (hV : 4 ≤ V) (hG : carry v V = 1)
    (hhead : OldestHead v V) (h2 : nextColumns v V 2 = 9) :
    OldestNineThird v V := by
  obtain ⟨hb2, hl2b, hl3b, hr3b, hl3eq, ht2⟩ :=
    late_column_facts v V 2 hv (by omega)
  change carry v 3 = (v 2 + carry v 2) / 10 at hl3eq
  change (v 2 + carry v (V-3)) / 10 = carry v (V-2) at ht2
  change carry v (V-3) ≤ 1 at hr3b
  have hr2b := carry_bounded v V hv.2.2.1 (V-2) (by omega)
  have hrs : carry v (V-2) = 0 ∨ carry v (V-2) = 1 := by omega
  obtain ⟨he2, he3⟩ := growing_late_emissions v V hv hV hG
  rw [h2] at he2
  rcases hhead with ⟨hv1, hl2, hr1⟩ | ⟨hv1, hl2, hr1⟩
  · rw [hv1, hl2] at he2
    rw [hl2] at hl3eq
    rcases hrs with hr2 | hr2
    · rw [hr2] at he2 ht2
      have hv2 : v 2 = 5 := by omega
      rw [hv2] at hl3eq
      exact Or.inl ⟨hv2, by omega, hr2⟩
    · rw [hr2] at he2 ht2
      have hv2 : v 2 = 14 := by omega
      rw [hv2] at hl3eq
      exact Or.inr ⟨hv2, by omega, hr2⟩
  · rw [hv1, hl2] at he2
    rw [hl2] at hl3eq
    rcases hrs with hr2 | hr2
    · rw [hr2] at he2 ht2
      have hv2 : v 2 = 5 := by omega
      rw [hv2] at hl3eq
      exact Or.inl ⟨hv2, by omega, hr2⟩
    · rw [hr2] at he2 ht2
      have hv2 : v 2 = 14 := by omega
      rw [hv2] at hl3eq
      exact Or.inr ⟨hv2, by omega, hr2⟩

private theorem growing_fourteen_third_bounds_fourth
    (v : Nat → Nat) (V : Nat) (hv : Admissible V v)
    (hV : 4 ≤ V) (hG : carry v V = 1)
    (hhead : OldestHead v V) (h2 : nextColumns v V 2 = 14) :
    nextColumns v V 3 ≤ 9 := by
  obtain ⟨hb2, hl2b, hl3b, hr3b, hl3eq, ht2⟩ :=
    late_column_facts v V 2 hv (by omega)
  change carry v 3 = (v 2 + carry v 2) / 10 at hl3eq
  change (v 2 + carry v (V-3)) / 10 = carry v (V-2) at ht2
  change carry v (V-3) ≤ 1 at hr3b
  have hr2b := carry_bounded v V hv.2.2.1 (V-2) (by omega)
  have hrs : carry v (V-2) = 0 ∨ carry v (V-2) = 1 := by omega
  obtain ⟨he2, he3⟩ := growing_late_emissions v V hv hV hG
  rw [h2] at he2
  rcases hhead with ⟨hv1, hl2, hr1⟩ | ⟨hv1, hl2, hr1⟩
  · rw [hv1, hl2] at he2
    rcases hrs with hr2 | hr2
    · rw [hr2] at he2
      omega
    · rw [hr2] at he2 ht2
      have hv2 : v 2 = 9 := by omega
      have hr3 : carry v (V-3) = 1 := by omega
      rw [hv2, hr3] at he3
      have hmod := Nat.mod_lt (v 3 + carry v 3) (by decide : 0 < 10)
      omega
  · rw [hv1, hl2] at he2
    rcases hrs with hr2 | hr2
    · rw [hr2] at he2
      omega
    · rw [hr2] at he2
      omega

private theorem growing_interval_fourth
    (v : Nat → Nat) (V y : Nat) (hv : Admissible V v)
    (hV : 4 ≤ V) (hG : carry v V = 1)
    (hthird : OldestNineThird v V)
    (hylo : 9 ≤ y) (hyhi : y ≤ 13) (h3 : nextColumns v V 3 = y) :
    OldestSplitFourth v V (y-5) (y+4) := by
  obtain ⟨hb3, hl3b, hl4b, hr4b, hl4eq, ht3⟩ :=
    late_column_facts v V 3 hv (by omega)
  change carry v 4 = (v 3 + carry v 3) / 10 at hl4eq
  change (v 3 + carry v (V-4)) / 10 = carry v (V-3) at ht3
  change carry v (V-4) ≤ 1 at hr4b
  have hr3b := carry_bounded v V hv.2.2.1 (V-3) (by omega)
  have hrs : carry v (V-3) = 0 ∨ carry v (V-3) = 1 := by omega
  obtain ⟨he2, he3⟩ := growing_late_emissions v V hv hV hG
  rw [h3] at he3
  rcases hthird with ⟨hv2, hl3, hr2⟩ | ⟨hv2, hl3, hr2⟩
  · rw [hv2, hl3] at he3
    rw [hl3] at hl4eq
    rcases hrs with hr3 | hr3
    · rw [hr3] at he3 ht3
      exact Or.inl ⟨by omega, by omega, hr3⟩
    · rw [hr3] at he3 ht3
      exact Or.inr ⟨by omega, by omega, hr3⟩
  · rw [hv2, hl3] at he3
    rw [hl3] at hl4eq
    rcases hrs with hr3 | hr3
    · rw [hr3] at he3 ht3
      exact Or.inl ⟨by omega, by omega, hr3⟩
    · rw [hr3] at he3 ht3
      exact Or.inr ⟨by omega, by omega, hr3⟩

theorem four_incoming_ten_four_eighteen_nine_return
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
    FourIncomingReturn v c b a V C B A := by
  have haProfile : NearestProfile a A :=
    ten_four_eighteen_nine_incoming_profile a A ha hW h0 h1 h2 h3
  have haProfileRetained : NearestProfile a A := haProfile
  obtain ⟨hA4, hA9, haNG, ha0, ha1, ha2, ha3,
      hal1, hal2, hal3, hal4, hah1, hah2, hah3, hah4⟩ := haProfile
  have hbOut0 : nextColumns b B 0 = 5 := (hba 0 (by omega)).trans ha0
  have hbOut1 : nextColumns b B 1 = 2 := (hba 1 (by omega)).trans ha1
  have hbOut2 : nextColumns b B 2 = 9 := (hba 2 (by omega)).trans ha2
  have hbOut3 : nextColumns b B 3 = 4 := (hba 3 (by omega)).trans ha3
  have hbClock := carry_bounded b B hb.2.2.1 B (Nat.le_refl B)
  have hbNG : carry b B = 0 := by
    by_cases hNG : carry b B = 0
    · exact hNG
    · have hG : carry b B = 1 := by omega
      have hGrowWidth : B+1 = A := by
        simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hBA
      exact False.elim (growing_five_two_impossible b B hb (by omega) hG
        hbOut0 hbOut1)
  have hBA' : B = A := by simpa only [nextWidth, hbNG, if_true] using hBA
  have hB9 : 9 ≤ B := by omega
  have hbl0 : carry b 0 = 0 := rfl
  obtain ⟨bb0, bl0, bl1, bh1, hbl1eq, bht0, be0⟩ :=
    late_nongrowing_cell b B 0 hb (by omega) hbNG
  change carry b 1 = (b 0 + carry b 0) / 10 at hbl1eq
  change carry b (B-1) ≤ 1 at bh1
  change (b 0 + carry b (B-1)) / 10 = carry b B at bht0
  change (b 0 + carry b 0) % 10 + (b 0 + carry b (B-1)) % 10 =
    nextColumns b B 0 at be0
  rw [hbNG] at bht0
  rw [hbOut0, hbl0, Nat.add_zero] at be0
  have hb0 : b 0 = 2 := by omega
  have hbh1 : carry b (B-1) = 1 := by omega
  have hbl1 : carry b 1 = 0 := by
    rw [hb0, hbl0] at hbl1eq
    omega
  obtain ⟨bb1, bl1b, bl2, bh2, hbl2eq, bht1, be1⟩ :=
    late_nongrowing_cell b B 1 hb (by omega) hbNG
  change carry b 2 = (b 1 + carry b 1) / 10 at hbl2eq
  change carry b (B-2) ≤ 1 at bh2
  change (b 1 + carry b (B-2)) / 10 = carry b (B-1) at bht1
  change (b 1 + carry b 1) % 10 + (b 1 + carry b (B-2)) % 10 =
    nextColumns b B 1 at be1
  rw [hbh1] at bht1
  rw [hbOut1, hbl1, Nat.add_zero] at be1
  have hb1 : b 1 = 11 := by omega
  have hbh2 : carry b (B-2) = 0 := by omega
  have hbl2 : carry b 2 = 1 := by
    rw [hb1, hbl1] at hbl2eq
    omega
  obtain ⟨bb2, bl2b, bl3, bh3, hbl3eq, bht2, be2⟩ :=
    late_nongrowing_cell b B 2 hb (by omega) hbNG
  change carry b 3 = (b 2 + carry b 2) / 10 at hbl3eq
  change (b 2 + carry b (B-3)) / 10 = carry b (B-2) at bht2
  change (b 2 + carry b 2) % 10 + (b 2 + carry b (B-3)) % 10 =
    nextColumns b B 2 at be2
  change carry b (B-3) ≤ 1 at bh3
  rw [hbh2] at bht2
  rw [hbOut2, hbl2] at be2
  have hb2Cases : b 2 = 4 ∨ b 2 = 9 := by omega
  have hbh3 : carry b (B-3) = 0 := by omega
  obtain ⟨bb3, bl3b, bl4, bh4, hbl4eq, bht3, be3⟩ :=
    late_nongrowing_cell b B 3 hb (by omega) hbNG
  change carry b 4 = (b 3 + carry b 3) / 10 at hbl4eq
  change (b 3 + carry b (B-4)) / 10 = carry b (B-3) at bht3
  change (b 3 + carry b 3) % 10 + (b 3 + carry b (B-4)) % 10 =
    nextColumns b B 3 at be3
  change carry b (B-4) ≤ 1 at bh4
  rw [hbh3] at bht3
  rw [hbOut3] at be3
  have hb2 : b 2 = 9 := by
    rcases hb2Cases with hb2Four | hb2Nine
    · have hbl3Zero : carry b 3 = 0 := by
        rw [hb2Four, hbl2] at hbl3eq
        omega
      have hb3Two : b 3 = 2 := by
        rw [hbl3Zero] at be3
        omega
      have hFourth := two_incoming_two_eleven_four_fourth_cases
        v c V C hv hc hVC hvc (by omega)
        ((hcb 0 (by omega)).trans hb0)
        ((hcb 1 (by omega)).trans hb1)
        ((hcb 2 (by omega)).trans hb2Four)
      have hj3 := hcb 3 (by omega)
      rw [hj3, hb3Two] at hFourth
      omega
    · exact hb2Nine
  have hbl3 : carry b 3 = 1 := by
    rw [hb2, hbl2] at hbl3eq
    omega
  rw [hbl3] at be3
  have hb3 : b 3 = 1 := by omega
  have hbh4 : carry b (B-4) = 1 := by omega
  have hbl4 : carry b 4 = 0 := by
    rw [hb3, hbl3] at hbl4eq
    omega
  have hbProfile : SecondProfile b B :=
    ⟨hB9, hbNG, hb0, hb1, hb2, hb3,
      hbl1, hbl2, hbl3, hbl4, hbh1, hbh2, hbh3, hbh4⟩
  have hClock := two_incoming_two_eleven_clock v c V C hv hc hVC hvc
    (by omega) ((hcb 0 (by omega)).trans hb0) ((hcb 1 (by omega)).trans hb1)
  have hClockRetained := hClock
  obtain ⟨hV4, hC5, hVplus, hvG, hcNG, hc0, hc1, hcl1, hcl2,
      hch1, hch2, hv0, hvl1, hHead⟩ := hClock
  have hCB' : C = B := by simpa only [nextWidth, hcNG, if_true] using hCB
  have hC9 : 9 ≤ C := by omega
  have hV8 : 8 ≤ V := by omega
  have hcOut2 : nextColumns c C 2 = 9 := (hcb 2 (by omega)).trans hb2
  have hcOut3 : nextColumns c C 3 = 1 := (hcb 3 (by omega)).trans hb3
  obtain ⟨cb2, cl2, cl3, ch3, hcl3eq, cht2, ce2⟩ :=
    late_nongrowing_cell c C 2 hc (by omega) hcNG
  change carry c 3 = (c 2 + carry c 2) / 10 at hcl3eq
  change (c 2 + carry c (C-3)) / 10 = carry c (C-2) at cht2
  change (c 2 + carry c 2) % 10 + (c 2 + carry c (C-3)) % 10 =
    nextColumns c C 2 at ce2
  change carry c (C-3) ≤ 1 at ch3
  rw [hch2] at cht2
  rw [hcOut2, hcl2, Nat.add_zero] at ce2
  have hc2Cases : c 2 = 9 ∨ c 2 = 14 := by omega
  have hch3 : carry c (C-3) = 1 := by omega
  obtain ⟨cb3, cl3b, cl4, ch4, hcl4eq, cht3, ce3⟩ :=
    late_nongrowing_cell c C 3 hc (by omega) hcNG
  change carry c 4 = (c 3 + carry c 3) / 10 at hcl4eq
  change (c 3 + carry c (C-4)) / 10 = carry c (C-3) at cht3
  change (c 3 + carry c 3) % 10 + (c 3 + carry c (C-4)) % 10 =
    nextColumns c C 3 at ce3
  change carry c (C-4) ≤ 1 at ch4
  rw [hch3] at cht3
  rw [hcOut3] at ce3
  have hc3 : c 3 = 10 := by
    rcases hc2Cases with hc2Nine | hc2Fourteen
    · have hcl3Zero : carry c 3 = 0 := by
        rw [hc2Nine, hcl2] at hcl3eq
        omega
      rw [hcl3Zero] at ce3
      omega
    · have hcl3One : carry c 3 = 1 := by
        rw [hc2Fourteen, hcl2] at hcl3eq
        omega
      rw [hcl3One] at ce3
      omega
  have hOldestHead : OldestHead v V := hHead
  have hc2 : c 2 = 9 := by
    rcases hc2Cases with hc2Nine | hc2Fourteen
    · exact hc2Nine
    · have hFourthBound := growing_fourteen_third_bounds_fourth
        v V hv hV4 hvG hOldestHead ((hvc 2 (by omega)).trans hc2Fourteen)
      have hj3 := hvc 3 (by omega)
      rw [hj3, hc3] at hFourthBound
      omega
  have hcl3 : carry c 3 = 0 := by
    rw [hc2, hcl2] at hcl3eq
    omega
  have hch4 : carry c (C-4) = 1 := by
    rw [hc3, hcl3] at ce3
    omega
  have hcl4 : carry c 4 = 1 := by
    rw [hc3, hcl3] at hcl4eq
    omega
  have hcProfile : ThirdProfile c C :=
    ⟨hC9, hcNG, hc0, hc1, hc2, hc3,
      hcl1, hcl2, hcl3, hcl4, hch1, hch2, hch3, hch4⟩
  have hThird : OldestNineThird v V :=
    growing_nine_third v V hv hV4 hvG hOldestHead
      ((hvc 2 (by omega)).trans hc2)
  have hFourth : OldestSplitFourth v V 5 14 :=
    growing_interval_fourth v V 10 hv hV4 hvG hThird (by decide) (by decide)
      ((hvc 3 (by omega)).trans hc3)
  exact ⟨hBA', hCB', hClockRetained, haProfileRetained, hbProfile, hcProfile, hV8, hThird, hFourth⟩

#print axioms four_incoming_ten_four_eighteen_nine_return

end P196.Actual196NongrowthAdjacency.ZeroGapTenFourEighteenNineFourIncomingReturn
