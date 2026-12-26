import P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement
import P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock

/-!
SOURCE_ONLY_NATIVE_PENDING.
Four SAME incoming edges into paired10/5/9/9. The nearest-growing arm is
unchanged. All surviving tails retain actual low and reflected cuts.
This is a necessary return, not an occurrence or exclusion claim.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases
open P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingRefinement
open P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock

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

/-- Output14 retains its additional correlation when v3=9. -/
def OldestFourteenFourth (v : Nat → Nat) (V : Nat) : Prop :=
  (v 2 = 5 ∧ carry v 3 = 0 ∧ carry v (V-2) = 0 ∧
   v 3 = 9 ∧ carry v 4 = 0 ∧ carry v (V-3) = 0 ∧ carry v (V-4) = 0) ∨
  (v 3 = 18 ∧ carry v 4 = 1 ∧ carry v (V-3) = 1)

def OldestThirteenEight (v : Nat → Nat) (V : Nat) : Prop :=
  v 2 = 18 ∧ carry v 3 = 1 ∧ carry v (V-2) = 1 ∧
  v 3 = 9 ∧ carry v 4 = 1 ∧ carry v (V-3) = 0 ∧ carry v (V-4) = 0

def ThirdOldestTail (v c b : Nat → Nat) (V C : Nat) : Prop :=
  (b 2 = 9 ∧ b 3 = 4 ∧
   c 2 = 9 ∧ carry c 3 = 0 ∧ carry c (C-3) = 1 ∧
   c 3 = 12 ∧ carry c 4 = 1 ∧ carry c (C-4) = 0 ∧
   OldestNineThird v V ∧ OldestSplitFourth v V 7 16) ∨
  (b 2 = 9 ∧ b 3 = 9 ∧
   c 2 = 9 ∧ carry c 3 = 0 ∧ carry c (C-3) = 1 ∧
   OldestNineThird v V ∧
   ((c 3 = 9 ∧ carry c 4 = 0 ∧ carry c (C-4) = 1 ∧
     OldestSplitFourth v V 4 13) ∨
    (c 3 = 14 ∧ carry c 4 = 1 ∧ carry c (C-4) = 1 ∧
     OldestFourteenFourth v V))) ∨
  (b 2 = 9 ∧ b 3 = 6 ∧
   c 2 = 9 ∧ carry c 3 = 0 ∧ carry c (C-3) = 1 ∧
   c 3 = 13 ∧ carry c 4 = 1 ∧ carry c (C-4) = 0 ∧
   OldestNineThird v V ∧ OldestSplitFourth v V 8 17) ∨
  (b 2 = 6 ∧ b 3 = 17 ∧
   c 2 = 13 ∧ carry c 3 = 1 ∧ carry c (C-3) = 0 ∧
   c 3 = 8 ∧ carry c 4 = 0 ∧ carry c (C-4) = 0 ∧
   OldestThirteenEight v V)

/-- The entire prior growing arm and all old a/b profiles are retained. -/
def FourIncomingReturn (v c b a : Nat → Nat) (V C B A : Nat) : Prop :=
  (carry a A = 1 ∧ GrowingProfile a A) ∨
  (carry a A = 0 ∧ carry b B = 0 ∧ B = A ∧
   NongrowingProfile a A ∧ RefinedSecondProfile b a B ∧
   C = B ∧ TwoElevenIncomingClockProfile v c V C ∧
   ThirdOldestTail v c b V C)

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
  change carry v 3 ≤ 1 at hl3b
  change carry v (V-3) ≤ 1 at hr3b
  change carry v 3 = (v 2 + carry v 2) / 10 at hl3eq
  change (v 2 + carry v (V-3)) / 10 = carry v (V-2) at ht2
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
  change carry v 3 ≤ 1 at hl3b
  change carry v (V-3) ≤ 1 at hr3b
  change carry v 3 = (v 2 + carry v 2) / 10 at hl3eq
  change (v 2 + carry v (V-3)) / 10 = carry v (V-2) at ht2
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
  change carry v 4 ≤ 1 at hl4b
  change carry v (V-4) ≤ 1 at hr4b
  change carry v 4 = (v 3 + carry v 3) / 10 at hl4eq
  change (v 3 + carry v (V-4)) / 10 = carry v (V-3) at ht3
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

private theorem growing_fourteen_fourth
    (v : Nat → Nat) (V : Nat) (hv : Admissible V v)
    (hV : 4 ≤ V) (hG : carry v V = 1)
    (hthird : OldestNineThird v V) (h3 : nextColumns v V 3 = 14) :
    OldestFourteenFourth v V := by
  obtain ⟨hb3, hl3b, hl4b, hr4b, hl4eq, ht3⟩ :=
    late_column_facts v V 3 hv (by omega)
  change carry v 4 ≤ 1 at hl4b
  change carry v (V-4) ≤ 1 at hr4b
  change carry v 4 = (v 3 + carry v 3) / 10 at hl4eq
  change (v 3 + carry v (V-4)) / 10 = carry v (V-3) at ht3
  have hr3b := carry_bounded v V hv.2.2.1 (V-3) (by omega)
  have hrs : carry v (V-3) = 0 ∨ carry v (V-3) = 1 := by omega
  obtain ⟨he2, he3⟩ := growing_late_emissions v V hv hV hG
  rw [h3] at he3
  rcases hthird with ⟨hv2, hl3, hr2⟩ | ⟨hv2, hl3, hr2⟩
  · rw [hv2, hl3] at he3
    rw [hl3] at hl4eq
    rcases hrs with hr3 | hr3
    · rw [hr3] at he3 ht3
      exact Or.inl ⟨hv2, hl3, hr2, by omega, by omega, hr3, by omega⟩
    · rw [hr3] at he3 ht3
      exact Or.inr ⟨by omega, by omega, hr3⟩
  · rw [hv2, hl3] at he3
    rw [hl3] at hl4eq
    rcases hrs with hr3 | hr3
    · rw [hr3] at he3
      omega
    · rw [hr3] at he3 ht3
      exact Or.inr ⟨by omega, by omega, hr3⟩

private theorem growing_thirteen_eight
    (v : Nat → Nat) (V : Nat) (hv : Admissible V v)
    (hV : 4 ≤ V) (hG : carry v V = 1)
    (hhead : OldestHead v V)
    (h2 : nextColumns v V 2 = 13) (h3 : nextColumns v V 3 = 8) :
    OldestThirteenEight v V := by
  obtain ⟨hb2, hl2b, hl3b, hr3b, hl3eq, ht2⟩ :=
    late_column_facts v V 2 hv (by omega)
  change carry v 3 ≤ 1 at hl3b
  change carry v (V-3) ≤ 1 at hr3b
  change carry v 3 = (v 2 + carry v 2) / 10 at hl3eq
  change (v 2 + carry v (V-3)) / 10 = carry v (V-2) at ht2
  obtain ⟨hb3, hl3b', hl4b, hr4b, hl4eq, ht3⟩ :=
    late_column_facts v V 3 hv (by omega)
  change carry v 4 ≤ 1 at hl4b
  change carry v (V-4) ≤ 1 at hr4b
  change carry v 4 = (v 3 + carry v 3) / 10 at hl4eq
  change (v 3 + carry v (V-4)) / 10 = carry v (V-3) at ht3
  have hr2b := carry_bounded v V hv.2.2.1 (V-2) (by omega)
  have hrs : carry v (V-2) = 0 ∨ carry v (V-2) = 1 := by omega
  obtain ⟨he2, he3⟩ := growing_late_emissions v V hv hV hG
  rw [h2] at he2
  rw [h3] at he3
  have hthird :
      (v 2 = 9 ∧ carry v 3 = 0 ∧ carry v (V-2) = 0 ∧ carry v (V-3) = 0) ∨
      (v 2 = 18 ∧ carry v 3 = 1 ∧ carry v (V-2) = 1) := by
    rcases hhead with ⟨hv1, hl2, hr1⟩ | ⟨hv1, hl2, hr1⟩
    · rw [hv1, hl2] at he2
      rw [hl2] at hl3eq
      rcases hrs with hr2 | hr2
      · rw [hr2] at he2 ht2
        have hv2 : v 2 = 9 := by omega
        rw [hv2] at hl3eq ht2
        exact Or.inl ⟨hv2, by omega, hr2, by omega⟩
      · rw [hr2] at he2 ht2
        have hv2 : v 2 = 18 := by omega
        rw [hv2] at hl3eq
        exact Or.inr ⟨hv2, by omega, hr2⟩
    · rw [hv1, hl2] at he2
      rw [hl2] at hl3eq
      rcases hrs with hr2 | hr2
      · rw [hr2] at he2
        omega
      · rw [hr2] at he2 ht2
        have hv2 : v 2 = 18 := by omega
        rw [hv2] at hl3eq
        exact Or.inr ⟨hv2, by omega, hr2⟩
  rcases hthird with ⟨hv2, hl3, hr2, hr3⟩ | ⟨hv2, hl3, hr2⟩
  · rw [hv2, hl3, hr3] at he3
    omega
  · rw [hv2, hl3] at he3
    rw [hl3] at hl4eq
    have hrCases : carry v (V-3) = 0 ∨ carry v (V-3) = 1 := by omega
    rcases hrCases with hr3 | hr3
    · rw [hr3] at he3 ht3
      exact ⟨hv2, hl3, hr2, by omega, by omega, hr3, by omega⟩
    · rw [hr3] at he3
      omega

private theorem nongrowing_nine_third
    (v c : Nat → Nat) (V C : Nat)
    (hv : Admissible V v) (hc : Admissible C c)
    (hV : 4 ≤ V) (hC : 5 ≤ C)
    (hvG : carry v V = 1) (hcNG : carry c C = 0)
    (hvc : ∀ i, i < C → nextColumns v V i = c i)
    (hhead : OldestHead v V)
    (hl2 : carry c 2 = 0) (hr2 : carry c (C-2) = 1)
    (h2 : nextColumns c C 2 = 9)
    (h3 : nextColumns c C 3 = 4 ∨ nextColumns c C 3 = 9 ∨ nextColumns c C 3 = 6) :
    c 2 = 9 ∧ carry c 3 = 0 ∧ carry c (C-3) = 1 := by
  obtain ⟨hb2, hl2b, hl3b, hr3b, hl3eq, ht2, he2⟩ :=
    late_nongrowing_cell c C 2 hc (by omega) hcNG
  change carry c 3 ≤ 1 at hl3b
  change carry c (C-3) ≤ 1 at hr3b
  change carry c 3 = (c 2 + carry c 2) / 10 at hl3eq
  change (c 2 + carry c (C-3)) / 10 = carry c (C-2) at ht2
  change (c 2 + carry c 2) % 10 + (c 2 + carry c (C-3)) % 10 =
    nextColumns c C 2 at he2
  obtain ⟨hb3, hl3b', hl4b, hr4b, hl4eq, ht3, he3⟩ :=
    late_nongrowing_cell c C 3 hc (by omega) hcNG
  change carry c 4 ≤ 1 at hl4b
  change carry c (C-4) ≤ 1 at hr4b
  change carry c 4 = (c 3 + carry c 3) / 10 at hl4eq
  change (c 3 + carry c (C-4)) / 10 = carry c (C-3) at ht3
  change (c 3 + carry c 3) % 10 + (c 3 + carry c (C-4)) % 10 =
    nextColumns c C 3 at he3
  rw [hl2, h2] at he2
  rw [hl2] at hl3eq
  rw [hr2] at ht2
  have hposs :
      (c 2 = 9 ∧ carry c 3 = 0 ∧ carry c (C-3) = 1) ∨
      (c 2 = 14 ∧ carry c 3 = 1 ∧ carry c (C-3) = 1) := by
    have hrs : carry c (C-3) = 0 ∨ carry c (C-3) = 1 := by omega
    rcases hrs with hr3 | hr3
    · rw [hr3] at he2 ht2
      omega
    · rw [hr3] at he2 ht2
      have hc2 : c 2 = 9 ∨ c 2 = 14 := by omega
      rcases hc2 with hc2 | hc2
      · rw [hc2] at hl3eq
        exact Or.inl ⟨hc2, by omega, hr3⟩
      · rw [hc2] at hl3eq
        exact Or.inr ⟨hc2, by omega, hr3⟩
  rcases hposs with hgood | ⟨hc2, hl3, hr3⟩
  · exact hgood
  · have hv2 : nextColumns v V 2 = 14 := (hvc 2 (by omega)).trans hc2
    have hbound := growing_fourteen_third_bounds_fourth v V hv hV hvG hhead hv2
    rw [hvc 3 (by omega)] at hbound
    rw [hl3] at he3
    rw [hr3] at ht3
    rcases h3 with h3 | h3 | h3
    · rw [h3] at he3
      omega
    · rw [h3] at he3
      omega
    · rw [h3] at he3
      omega

private theorem nongrowing_six_third
    (c : Nat → Nat) (C : Nat) (hc : Admissible C c) (hC : 5 ≤ C)
    (hcNG : carry c C = 0)
    (hl2 : carry c 2 = 0) (hr2 : carry c (C-2) = 1)
    (h2 : nextColumns c C 2 = 6) :
    c 2 = 13 ∧ carry c 3 = 1 ∧ carry c (C-3) = 0 := by
  obtain ⟨hb2, hl2b, hl3b, hr3b, hl3eq, ht2, he2⟩ :=
    late_nongrowing_cell c C 2 hc (by omega) hcNG
  change carry c 3 ≤ 1 at hl3b
  change carry c (C-3) ≤ 1 at hr3b
  change carry c 3 = (c 2 + carry c 2) / 10 at hl3eq
  change (c 2 + carry c (C-3)) / 10 = carry c (C-2) at ht2
  change (c 2 + carry c 2) % 10 + (c 2 + carry c (C-3)) % 10 =
    nextColumns c C 2 at he2
  rw [hl2, h2] at he2
  rw [hl2] at hl3eq
  rw [hr2] at ht2
  have hrs : carry c (C-3) = 0 ∨ carry c (C-3) = 1 := by omega
  rcases hrs with hr3 | hr3
  · rw [hr3] at he2 ht2
    have hc2 : c 2 = 13 := by omega
    rw [hc2] at hl3eq
    exact ⟨hc2, by omega, hr3⟩
  · rw [hr3] at he2 ht2
    omega

private theorem nongrowing_four_or_six_fourth
    (c : Nat → Nat) (C y : Nat) (hc : Admissible C c) (hC : 5 ≤ C)
    (hcNG : carry c C = 0)
    (hl3 : carry c 3 = 0) (hr3 : carry c (C-3) = 1)
    (hy : y = 4 ∨ y = 6) (h3 : nextColumns c C 3 = y) :
    c 3 = 10+y/2 ∧ carry c 4 = 1 ∧ carry c (C-4) = 0 := by
  obtain ⟨hb3, hl3b, hl4b, hr4b, hl4eq, ht3, he3⟩ :=
    late_nongrowing_cell c C 3 hc (by omega) hcNG
  change carry c 4 ≤ 1 at hl4b
  change carry c (C-4) ≤ 1 at hr4b
  change carry c 4 = (c 3 + carry c 3) / 10 at hl4eq
  change (c 3 + carry c (C-4)) / 10 = carry c (C-3) at ht3
  change (c 3 + carry c 3) % 10 + (c 3 + carry c (C-4)) % 10 =
    nextColumns c C 3 at he3
  rw [hl3, h3] at he3
  rw [hl3] at hl4eq
  rw [hr3] at ht3
  have hrs : carry c (C-4) = 0 ∨ carry c (C-4) = 1 := by omega
  rcases hy with hy | hy
  · rw [hy] at he3 ⊢
    rcases hrs with hr4 | hr4
    · rw [hr4] at he3 ht3
      exact ⟨by omega, by omega, hr4⟩
    · rw [hr4] at he3 ht3
      omega
  · rw [hy] at he3 ⊢
    rcases hrs with hr4 | hr4
    · rw [hr4] at he3 ht3
      exact ⟨by omega, by omega, hr4⟩
    · rw [hr4] at he3 ht3
      omega

private theorem nongrowing_nine_fourth
    (c : Nat → Nat) (C : Nat) (hc : Admissible C c) (hC : 5 ≤ C)
    (hcNG : carry c C = 0)
    (hl3 : carry c 3 = 0) (hr3 : carry c (C-3) = 1)
    (h3 : nextColumns c C 3 = 9) :
    (c 3 = 9 ∧ carry c 4 = 0 ∧ carry c (C-4) = 1) ∨
    (c 3 = 14 ∧ carry c 4 = 1 ∧ carry c (C-4) = 1) := by
  obtain ⟨hb3, hl3b, hl4b, hr4b, hl4eq, ht3, he3⟩ :=
    late_nongrowing_cell c C 3 hc (by omega) hcNG
  change carry c 4 ≤ 1 at hl4b
  change carry c (C-4) ≤ 1 at hr4b
  change carry c 4 = (c 3 + carry c 3) / 10 at hl4eq
  change (c 3 + carry c (C-4)) / 10 = carry c (C-3) at ht3
  change (c 3 + carry c 3) % 10 + (c 3 + carry c (C-4)) % 10 =
    nextColumns c C 3 at he3
  rw [hl3, h3] at he3
  rw [hl3] at hl4eq
  rw [hr3] at ht3
  have hrs : carry c (C-4) = 0 ∨ carry c (C-4) = 1 := by omega
  rcases hrs with hr4 | hr4
  · rw [hr4] at he3 ht3
    omega
  · rw [hr4] at he3 ht3
    have hc3 : c 3 = 9 ∨ c 3 = 14 := by omega
    rcases hc3 with hc3 | hc3
    · rw [hc3] at hl4eq
      exact Or.inl ⟨hc3, by omega, hr4⟩
    · rw [hc3] at hl4eq
      exact Or.inr ⟨hc3, by omega, hr4⟩

private theorem nongrowing_seventeen_fourth
    (c : Nat → Nat) (C : Nat) (hc : Admissible C c) (hC : 5 ≤ C)
    (hcNG : carry c C = 0)
    (hl3 : carry c 3 = 1) (hr3 : carry c (C-3) = 0)
    (h3 : nextColumns c C 3 = 17) :
    c 3 = 8 ∧ carry c 4 = 0 ∧ carry c (C-4) = 0 := by
  obtain ⟨hb3, hl3b, hl4b, hr4b, hl4eq, ht3, he3⟩ :=
    late_nongrowing_cell c C 3 hc (by omega) hcNG
  change carry c 4 ≤ 1 at hl4b
  change carry c (C-4) ≤ 1 at hr4b
  change carry c 4 = (c 3 + carry c 3) / 10 at hl4eq
  change (c 3 + carry c (C-4)) / 10 = carry c (C-3) at ht3
  change (c 3 + carry c 3) % 10 + (c 3 + carry c (C-4)) % 10 =
    nextColumns c C 3 at he3
  rw [hl3, h3] at he3
  rw [hl3] at hl4eq
  rw [hr3] at ht3
  have hrs : carry c (C-4) = 0 ∨ carry c (C-4) = 1 := by omega
  rcases hrs with hr4 | hr4
  · rw [hr4] at he3 ht3
    exact ⟨by omega, by omega, hr4⟩
  · rw [hr4] at he3 ht3
    omega

/-- Full four-SAME-edge return; all earlier clocks and width bounds are derived. -/
theorem four_incoming_ten_five_nine_nine_return
    (v c b a : Nat → Nat) (V C B A : Nat)
    (hv : Admissible V v) (hc : Admissible C c)
    (hb : Admissible B b) (ha : Admissible A a)
    (hVC : nextWidth v V = C)
    (hvc : ∀ i, i < C → nextColumns v V i = c i)
    (hCB : nextWidth c C = B)
    (hcb : ∀ i, i < B → nextColumns c C i = b i)
    (hBA : nextWidth b B = A)
    (hba : ∀ i, i < A → nextColumns b B i = a i)
    (hW : 4 ≤ nextWidth a A)
    (h0 : nextColumns a A 0 = 10)
    (h1 : nextColumns a A 1 = 5)
    (h2 : nextColumns a A 2 = 9)
    (h3 : nextColumns a A 3 = 9) :
    FourIncomingReturn v c b a V C B A := by
  have hold := four_incoming_ten_five_nine_nine_refinement
    v c b a V C B A hv hc hb ha hVC hvc hCB hcb hBA hba hW h0 h1 h2 h3
  rcases hold with hG | ⟨haNG, hbNG, hBAeq, haProfile, hbProfile⟩
  · exact Or.inl hG
  · have hbSaved := hbProfile
    rcases hbProfile with ⟨hB, hb0, hb1, hbl1, hbl2, hbr1, hbr2, htail⟩
    have hclock := two_incoming_two_eleven_clock v c V C hv hc hVC hvc
      (by rw [hCB]; exact hB)
      ((hcb 0 (by omega)).trans hb0)
      ((hcb 1 (by omega)).trans hb1)
    have hclockSaved := hclock
    rcases hclock with
      ⟨hV, hC, hVCeq, hvG, hcNG, hc0, hc1, hcl1, hcl2, hcr1, hcr2, hv0, hvl1, hvhead⟩
    have hvHead : OldestHead v V := hvhead
    have hCBeq : C = B := by simpa only [nextWidth, hcNG, if_true] using hCB
    have htailNew : ThirdOldestTail v c b V C := by
      rcases htail with hcase | hcase | hcase | hcase
      · rcases hcase with ⟨ha2, ha3, hb2, hb3, hbl3, hbl4, hbr3, hbr4⟩
        have he2 : nextColumns c C 2 = 9 := (hcb 2 (by omega)).trans hb2
        have he3 : nextColumns c C 3 = 4 := (hcb 3 (by omega)).trans hb3
        obtain ⟨hc2, hcl3, hcr3⟩ := nongrowing_nine_third
          v c V C hv hc hV hC hvG hcNG hvc hvHead hcl2 hcr2 he2 (Or.inl he3)
        obtain ⟨hc3, hcl4, hcr4⟩ := nongrowing_four_or_six_fourth
          c C 4 hc hC hcNG hcl3 hcr3 (Or.inl rfl) he3
        have hvThird := growing_nine_third v V hv hV hvG hvHead
          ((hvc 2 (by omega)).trans hc2)
        have hvFourth : OldestSplitFourth v V 7 16 :=
          growing_interval_fourth v V 12 hv hV hvG hvThird (by decide) (by decide)
            ((hvc 3 (by omega)).trans hc3)
        exact Or.inl ⟨hb2, hb3, hc2, hcl3, hcr3, hc3, hcl4, hcr4, hvThird, hvFourth⟩
      · rcases hcase with ⟨ha2, ha3, hb2, hb3, hbl3, hbl4, hbr3, hbr4⟩
        have he2 : nextColumns c C 2 = 9 := (hcb 2 (by omega)).trans hb2
        have he3 : nextColumns c C 3 = 9 := (hcb 3 (by omega)).trans hb3
        obtain ⟨hc2, hcl3, hcr3⟩ := nongrowing_nine_third
          v c V C hv hc hV hC hvG hcNG hvc hvHead hcl2 hcr2 he2 (Or.inr (Or.inl he3))
        have hvThird := growing_nine_third v V hv hV hvG hvHead
          ((hvc 2 (by omega)).trans hc2)
        have hcFourth := nongrowing_nine_fourth c C hc hC hcNG hcl3 hcr3 he3
        refine Or.inr (Or.inl ⟨hb2, hb3, hc2, hcl3, hcr3, hvThird, ?_⟩)
        rcases hcFourth with ⟨hc3, hcl4, hcr4⟩ | ⟨hc3, hcl4, hcr4⟩
        · have hvFourth : OldestSplitFourth v V 4 13 :=
            growing_interval_fourth v V 9 hv hV hvG hvThird (by decide) (by decide)
              ((hvc 3 (by omega)).trans hc3)
          exact Or.inl ⟨hc3, hcl4, hcr4, hvFourth⟩
        · have hvFourth := growing_fourteen_fourth v V hv hV hvG hvThird
            ((hvc 3 (by omega)).trans hc3)
          exact Or.inr ⟨hc3, hcl4, hcr4, hvFourth⟩
      · rcases hcase with ⟨ha2, ha3, hb2, hb3, hbl3, hbl4, hbr3, hbr4⟩
        have he2 : nextColumns c C 2 = 9 := (hcb 2 (by omega)).trans hb2
        have he3 : nextColumns c C 3 = 6 := (hcb 3 (by omega)).trans hb3
        obtain ⟨hc2, hcl3, hcr3⟩ := nongrowing_nine_third
          v c V C hv hc hV hC hvG hcNG hvc hvHead hcl2 hcr2 he2 (Or.inr (Or.inr he3))
        obtain ⟨hc3, hcl4, hcr4⟩ := nongrowing_four_or_six_fourth
          c C 6 hc hC hcNG hcl3 hcr3 (Or.inr rfl) he3
        have hvThird := growing_nine_third v V hv hV hvG hvHead
          ((hvc 2 (by omega)).trans hc2)
        have hvFourth : OldestSplitFourth v V 8 17 :=
          growing_interval_fourth v V 13 hv hV hvG hvThird (by decide) (by decide)
            ((hvc 3 (by omega)).trans hc3)
        exact Or.inr (Or.inr (Or.inl
          ⟨hb2, hb3, hc2, hcl3, hcr3, hc3, hcl4, hcr4, hvThird, hvFourth⟩))
      · rcases hcase with ⟨ha2, ha3, hb2, hb3, hbl3, hbl4, hbr3, hbr4⟩
        have he2 : nextColumns c C 2 = 6 := (hcb 2 (by omega)).trans hb2
        have he3 : nextColumns c C 3 = 17 := (hcb 3 (by omega)).trans hb3
        obtain ⟨hc2, hcl3, hcr3⟩ :=
          nongrowing_six_third c C hc hC hcNG hcl2 hcr2 he2
        obtain ⟨hc3, hcl4, hcr4⟩ :=
          nongrowing_seventeen_fourth c C hc hC hcNG hcl3 hcr3 he3
        have hvTail := growing_thirteen_eight v V hv hV hvG hvHead
          ((hvc 2 (by omega)).trans hc2) ((hvc 3 (by omega)).trans hc3)
        exact Or.inr (Or.inr (Or.inr
          ⟨hb2, hb3, hc2, hcl3, hcr3, hc3, hcl4, hcr4, hvTail⟩))
    exact Or.inr ⟨haNG, hbNG, hBAeq, haProfile, hbSaved, hCBeq, hclockSaved, htailNew⟩

#print axioms four_incoming_ten_five_nine_nine_return

end P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn
