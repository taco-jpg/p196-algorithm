import P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes
import P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth

/-!
SOURCE_ONLY_NATIVE_PENDING.
Two actual incoming transitions into paired10/5/9/9 preserve both
nearest clock alternatives. The growing branch strengthens the existing
growing prefix restriction through the fourth cell. The nongrowing branch
forces the SAME preceding row to be nongrowing and retains all six
correlated four-column alternatives. No occurrence or exclusion is asserted.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes
open P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Exact alternatives for the nearest nongrowing row. -/
def NongrowingProfile (q : Nat → Nat) (L : Nat) : Prop :=
  4 ≤ L ∧ q 0 = 5 ∧ q 1 = 2 ∧
  carry q 1 = 0 ∧ carry q 2 = 0 ∧
  carry q (L-1) = 0 ∧ carry q (L-2) = 1 ∧ carry q (L-3) = 1 ∧
  ((q 2 = 9 ∧ carry q 3 = 0 ∧ carry q (L-4) = 1 ∧
    ((q 3 = 9 ∧ carry q 4 = 0) ∨ (q 3 = 14 ∧ carry q 4 = 1))) ∨
   (q 2 = 14 ∧ carry q 3 = 1 ∧ q 3 = 14 ∧
    carry q 4 = 1 ∧ carry q (L-4) = 0))

/-- The old growing restriction, strengthened by its exact fourth cell.
The final reflected cut is deliberately not constrained. -/
def GrowingProfile (q : Nat → Nat) (L : Nat) : Prop :=
  4 ≤ L ∧ q 0 = 9 ∧ q 1 = 15 ∧
  carry q 1 = 0 ∧ carry q 2 = 1 ∧ carry q (L-1) = 1 ∧
  ((q 2 = 3 ∧ carry q 3 = 0 ∧ carry q (L-2) = 0) ∨
   (q 2 = 12 ∧ carry q 3 = 1 ∧ carry q (L-2) = 1)) ∧
  ((q 3 = 6 ∧ carry q 4 = 0 ∧ carry q (L-3) = 0) ∨
   (q 3 = 15 ∧ carry q 4 = 1 ∧ carry q (L-3) = 1))

/-- The six correlated second-row alternatives, retaining the SAME a. -/
def SecondTail (b a : Nat → Nat) (B : Nat) : Prop :=
  (a 2 = 9 ∧ a 3 = 9 ∧ b 2 = 4 ∧ b 3 = 4 ∧
   carry b 3 = 0 ∧ carry b 4 = 0 ∧ carry b (B-3) = 0 ∧ carry b (B-4) = 1) ∨
  (a 2 = 9 ∧ a 3 = 9 ∧ b 2 = 9 ∧ b 3 = 4 ∧
   carry b 3 = 1 ∧ carry b 4 = 0 ∧ carry b (B-3) = 0 ∧ carry b (B-4) = 0) ∨
  (a 2 = 9 ∧ a 3 = 9 ∧ b 2 = 9 ∧ b 3 = 9 ∧
   carry b 3 = 1 ∧ carry b 4 = 1 ∧ carry b (B-3) = 0 ∧ carry b (B-4) = 0) ∨
  (a 2 = 9 ∧ a 3 = 14 ∧ b 2 = 4 ∧ b 3 = 7 ∧
   carry b 3 = 0 ∧ carry b 4 = 0 ∧ carry b (B-3) = 0 ∧ carry b (B-4) = 0) ∨
  (a 2 = 9 ∧ a 3 = 14 ∧ b 2 = 9 ∧ b 3 = 6 ∧
   carry b 3 = 1 ∧ carry b 4 = 0 ∧ carry b (B-3) = 0 ∧ carry b (B-4) = 1) ∨
  (a 2 = 14 ∧ a 3 = 14 ∧ b 2 = 6 ∧ b 3 = 17 ∧
   carry b 3 = 0 ∧ carry b 4 = 1 ∧ carry b (B-3) = 1 ∧ carry b (B-4) = 0)

def SecondProfile (b a : Nat → Nat) (B : Nat) : Prop :=
  4 ≤ B ∧ b 0 = 2 ∧ b 1 = 11 ∧
  carry b 1 = 0 ∧ carry b 2 = 1 ∧
  carry b (B-1) = 1 ∧ carry b (B-2) = 0 ∧ SecondTail b a B

/-- Necessary alternatives; no branch is claimed to occur. -/
def TwoIncomingCases (b a : Nat → Nat) (B A : Nat) : Prop :=
  (carry a A = 1 ∧ GrowingProfile a A) ∨
  (carry a A = 0 ∧ carry b B = 0 ∧ B = A ∧
   NongrowingProfile a A ∧ SecondProfile b a B)

private theorem actual_column_bounds
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    q i ≤ 18 ∧ carry q (L-1-i) ≤ 1 ∧
      (q i + carry q (L-1-i)) / 10 = carry q (L-i) := by
  refine ⟨hq.2.2.1 i hi, ?_, ?_⟩
  · exact carry_bounded q L hq.2.2.1 (L-1-i) (by omega)
  · exact (folded_carry_transition q L i hi hq.2.2.2.1).2.symm

private theorem actual_nongrowing_cell
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L)
    (hNG : carry q L = 0) :
    q i ≤ 18 ∧ carry q (L-1-i) ≤ 1 ∧
    (q i + carry q (L-1-i)) / 10 = carry q (L-i) ∧
    (q i + carry q i) % 10 + (q i + carry q (L-1-i)) % 10 =
      nextColumns q L i := by
  obtain ⟨hb, hh, ht⟩ := actual_column_bounds q L i hq hi
  exact ⟨hb, hh, ht, (folded_emission_no_overflow q L i hi
    hq.2.2.2.1 hNG).symm⟩

private theorem growing_successor_emission
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i+1 < L)
    (hG : carry q L = 1) :
    nextColumns q L (i+1) =
      (q (i+1) + carry q (i+1)) % 10 +
        (q i + carry q (L-(i+1))) % 10 := by
  have hd := folded_delay_update q L i (by omega) hq.2.2.2.1
  have hindex : L-1-i = L-(i+1) := by omega
  rw [hindex] at hd
  have he := folded_emission_overflow q L (i+1) hi hG
  rw [hd] at he
  exact he

private theorem growing_width_three_mirror
    (q : Nat → Nat) (L : Nat) (hL : L = 3)
    (hG : carry q L = 1) :
    nextColumns q L 0 = nextColumns q L 3 := by
  have hindex : L+1-1-0 = 3 := by omega
  have h := columnSum_symmetric (extended q L) (L+1) 0 (by omega)
  simpa only [nextColumns, hG, Nat.one_ne_zero, if_false, hindex] using h

private theorem nearest_nongrowing_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)
    (hNG : carry q L = 0)
    (h0 : nextColumns q L 0 = 10) (h1 : nextColumns q L 1 = 5)
    (h2 : nextColumns q L 2 = 9) (h3 : nextColumns q L 3 = 9) :
    NongrowingProfile q L := by
  have hlow1 := carry_bounded q L hq.2.2.1 1 (by omega)
  have hlow2 := carry_bounded q L hq.2.2.1 2 (by omega)
  have hlow3 := carry_bounded q L hq.2.2.1 3 (by omega)
  have hlow4 := carry_bounded q L hq.2.2.1 4 (by omega)
  have hl0 : carry q 0 = 0 := rfl
  have ix1 : L-1-1 = L-2 := by omega
  have ix2 : L-1-2 = L-3 := by omega
  have ix3 : L-1-3 = L-4 := by omega
  obtain ⟨hb0, hh1, ht0, he0⟩ := actual_nongrowing_cell q L 0 hq (by omega) hNG
  obtain ⟨hb1, hh2, ht1, he1⟩ := actual_nongrowing_cell q L 1 hq (by omega) hNG
  obtain ⟨hb2, hh3, ht2, he2⟩ := actual_nongrowing_cell q L 2 hq (by omega) hNG
  obtain ⟨hb3, hh4, ht3, he3⟩ := actual_nongrowing_cell q L 3 hq (by omega) hNG
  simp only [Nat.sub_zero] at hh1 ht0 he0
  simp only [ix1] at hh2 ht1 he1
  simp only [ix2] at hh3 ht2 he2
  simp only [ix3] at hh4 ht3 he3
  rw [hNG] at ht0
  rw [hl0, Nat.add_zero, h0] at he0
  rw [h1] at he1
  rw [h2] at he2
  have hl1eq : carry q 1 = (q 0 + carry q 0) / 10 := rfl
  have hl2eq : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  have hl3eq : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  have hl4eq : carry q 4 = (q 3 + carry q 3) / 10 := rfl
  rw [h3] at he3
  have hq0 : q 0 = 5 := by omega
  have hh1eq : carry q (L-1) = 0 := by omega
  have hl1 : carry q 1 = 0 := by omega
  rw [hl1] at he1 hl2eq
  have hq1 : q 1 = 2 := by omega
  have hh2eq : carry q (L-2) = 1 := by omega
  have hl2 : carry q 2 = 0 := by omega
  rw [hl2] at he2 hl3eq
  have hh3eq : carry q (L-3) = 1 := by omega
  have hq2 : q 2 = 9 ∨ q 2 = 14 := by omega
  refine ⟨hL, hq0, hq1, hl1, hl2, hh1eq, hh2eq, hh3eq, ?_⟩
  rcases hq2 with h9 | h14
  · left
    have hl3 : carry q 3 = 0 := by omega
    rw [hl3] at he3 hl4eq
    have hh4eq : carry q (L-4) = 1 := by omega
    have hq3 : q 3 = 9 ∨ q 3 = 14 := by omega
    refine ⟨h9, hl3, hh4eq, ?_⟩
    rcases hq3 with hlast9 | hlast14
    · exact Or.inl ⟨hlast9, by omega⟩
    · exact Or.inr ⟨hlast14, by omega⟩
  · right
    have hl3 : carry q 3 = 1 := by omega
    rw [hl3] at he3 hl4eq
    have hq3 : q 3 = 14 := by omega
    have hl4 : carry q 4 = 1 := by omega
    have hh4eq : carry q (L-4) = 0 := by omega
    exact ⟨h14, hl3, hq3, hl4, hh4eq⟩

private theorem nearest_growing_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q) (hL : 4 ≤ L)
    (hG : carry q L = 1)
    (h0 : nextColumns q L 0 = 10) (h1 : nextColumns q L 1 = 5)
    (h2 : nextColumns q L 2 = 9) (h3 : nextColumns q L 3 = 9) :
    GrowingProfile q L := by
  have hlow1 := carry_bounded q L hq.2.2.1 1 (by omega)
  have hlow2 := carry_bounded q L hq.2.2.1 2 (by omega)
  have hlow3 := carry_bounded q L hq.2.2.1 3 (by omega)
  have hlow4 := carry_bounded q L hq.2.2.1 4 (by omega)
  obtain ⟨_, _, _, hq0, hq1, hl1, hl2, hh1, hcases⟩ :=
    growing_outer_ten_eight_prefix_restriction
      q L hq hL hG h0 (Or.inl h1) (Or.inr h2) (Or.inl h3)
  have he3 := growing_successor_emission q L 2 hq (by omega) hG
  rw [h3] at he3
  change 9 = (q 3 + carry q 3) % 10 +
    (q 2 + carry q (L-3)) % 10 at he3
  obtain ⟨hb3, hh4, ht3⟩ := actual_column_bounds q L 3 hq (by omega)
  have ix3 : L-1-3 = L-4 := by omega
  rw [ix3] at hh4 ht3
  have hh3 := carry_bounded q L hq.2.2.1 (L-3) (by omega)
  have hl4eq : carry q 4 = (q 3 + carry q 3) / 10 := rfl
  have htail :
      (q 3 = 6 ∧ carry q 4 = 0 ∧ carry q (L-3) = 0) ∨
      (q 3 = 15 ∧ carry q 4 = 1 ∧ carry q (L-3) = 1) := by
    rcases hcases with hfirst | hsecond
    · obtain ⟨hq2, hl3, _⟩ := hfirst
      rw [hq2, hl3] at he3
      rw [hl3] at hl4eq
      have hHigh3Cases : carry q (L-3) = 0 ∨ carry q (L-3) = 1 := by omega
      rcases hHigh3Cases with hHigh3Zero | hHigh3One
      · rw [hHigh3Zero] at he3 ht3
        have hsix : q 3 = 6 := by omega
        exact Or.inl ⟨hsix, by omega, hHigh3Zero⟩
      · rw [hHigh3One] at he3 ht3
        have hfifteen : q 3 = 15 := by omega
        exact Or.inr ⟨hfifteen, by omega, hHigh3One⟩
    · obtain ⟨hq2, hl3, _⟩ := hsecond
      rw [hq2, hl3] at he3
      rw [hl3] at hl4eq
      have hHigh3Cases : carry q (L-3) = 0 ∨ carry q (L-3) = 1 := by omega
      rcases hHigh3Cases with hHigh3Zero | hHigh3One
      · rw [hHigh3Zero] at he3 ht3
        have hsix : q 3 = 6 := by omega
        exact Or.inl ⟨hsix, by omega, hHigh3Zero⟩
      · rw [hHigh3One] at he3 ht3
        have hfifteen : q 3 = 15 := by omega
        exact Or.inr ⟨hfifteen, by omega, hHigh3One⟩
  exact ⟨hL, hq0, hq1, hl1, hl2, hh1, hcases, htail⟩

private theorem nearest_all_clock_profile
    (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 10) (h1 : nextColumns q L 1 = 5)
    (h2 : nextColumns q L 2 = 9) (h3 : nextColumns q L 3 = 9) :
    (carry q L = 1 ∧ GrowingProfile q L) ∨
    (carry q L = 0 ∧ NongrowingProfile q L) := by
  have hb := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  have hclock : carry q L = 0 ∨ carry q L = 1 := by omega
  rcases hclock with hNG | hG
  · have hL : 4 ≤ L := by simpa [nextWidth, hNG] using hW
    exact Or.inr ⟨hNG, nearest_nongrowing_profile q L hq hL hNG h0 h1 h2 h3⟩
  · have hWL : 4 ≤ L+1 := by
      simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW
    have hL : 4 ≤ L := by
      by_cases hlarge : 4 ≤ L
      · exact hlarge
      · have hL3 : L = 3 := by omega
        have hm := growing_width_three_mirror q L hL3 hG
        omega
    exact Or.inl ⟨hG, nearest_growing_profile q L hq hL hG h0 h1 h2 h3⟩

private theorem second_nongrowing_profile
    (q a : Nat → Nat) (L A : Nat)
    (hq : Admissible L q) (hL : 4 ≤ L)
    (hNG : carry q L = 0) (ha : NongrowingProfile a A)
    (h0 : nextColumns q L 0 = 5) (h1 : nextColumns q L 1 = 2)
    (h2 : nextColumns q L 2 = a 2) (h3 : nextColumns q L 3 = a 3) :
    SecondProfile q a L := by
  have hlow1 := carry_bounded q L hq.2.2.1 1 (by omega)
  have hlow2 := carry_bounded q L hq.2.2.1 2 (by omega)
  have hlow3 := carry_bounded q L hq.2.2.1 3 (by omega)
  have hlow4 := carry_bounded q L hq.2.2.1 4 (by omega)
  have hl0 : carry q 0 = 0 := rfl
  have ix1 : L-1-1 = L-2 := by omega
  have ix2 : L-1-2 = L-3 := by omega
  have ix3 : L-1-3 = L-4 := by omega
  obtain ⟨hb0, hh1, ht0, he0⟩ := actual_nongrowing_cell q L 0 hq (by omega) hNG
  obtain ⟨hb1, hh2, ht1, he1⟩ := actual_nongrowing_cell q L 1 hq (by omega) hNG
  obtain ⟨hb2, hh3, ht2, he2⟩ := actual_nongrowing_cell q L 2 hq (by omega) hNG
  obtain ⟨hb3, hh4, ht3, he3⟩ := actual_nongrowing_cell q L 3 hq (by omega) hNG
  simp only [Nat.sub_zero] at hh1 ht0 he0
  simp only [ix1] at hh2 ht1 he1
  simp only [ix2] at hh3 ht2 he2
  simp only [ix3] at hh4 ht3 he3
  rw [hNG] at ht0
  rw [hl0, Nat.add_zero, h0] at he0
  rw [h1] at he1
  rw [h2] at he2
  have hl1eq : carry q 1 = (q 0 + carry q 0) / 10 := rfl
  have hl2eq : carry q 2 = (q 1 + carry q 1) / 10 := rfl
  have hl3eq : carry q 3 = (q 2 + carry q 2) / 10 := rfl
  have hl4eq : carry q 4 = (q 3 + carry q 3) / 10 := rfl
  rw [h3] at he3
  have hq0 : q 0 = 2 := by omega
  have hh1eq : carry q (L-1) = 1 := by omega
  have hl1 : carry q 1 = 0 := by omega
  rw [hl1] at he1 hl2eq
  have hq1 : q 1 = 11 := by omega
  have hh2eq : carry q (L-2) = 0 := by omega
  have hl2 : carry q 2 = 1 := by omega
  rw [hl2] at he2 hl3eq
  rcases ha with ⟨_, _, _, _, _, _, _, _, hacases⟩
  refine ⟨hL, hq0, hq1, hl1, hl2, hh1eq, hh2eq, ?_⟩
  unfold SecondTail
  rcases hacases with hanine | hafourteen
  · obtain ⟨ha2, _, _, ha3cases⟩ := hanine
    have hq2 : q 2 = 4 ∨ q 2 = 9 := by omega
    have hh3eq : carry q (L-3) = 0 := by omega
    rcases ha3cases with ⟨ha3, _⟩ | ⟨ha3, _⟩
    · rcases hq2 with hfour | hnine
      · have hl3 : carry q 3 = 0 := by omega
        rw [hl3] at he3 hl4eq
        have hq3 : q 3 = 4 := by omega
        have hl4 : carry q 4 = 0 := by omega
        have hh4eq : carry q (L-4) = 1 := by omega
        exact Or.inl ⟨ha2, ha3, hfour, hq3, hl3, hl4, hh3eq, hh4eq⟩
      · have hl3 : carry q 3 = 1 := by omega
        rw [hl3] at he3 hl4eq
        have hh4eq : carry q (L-4) = 0 := by omega
        have hq3 : q 3 = 4 ∨ q 3 = 9 := by omega
        rcases hq3 with hfourlast | hninelast
        · exact Or.inr (Or.inl ⟨ha2, ha3, hnine, hfourlast, hl3, by omega, hh3eq, hh4eq⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨ha2, ha3, hnine, hninelast, hl3, by omega, hh3eq, hh4eq⟩))
    · rcases hq2 with hfour | hnine
      · have hl3 : carry q 3 = 0 := by omega
        rw [hl3] at he3 hl4eq
        have hq3 : q 3 = 7 := by omega
        have hl4 : carry q 4 = 0 := by omega
        have hh4eq : carry q (L-4) = 0 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inl
          ⟨ha2, ha3, hfour, hq3, hl3, hl4, hh3eq, hh4eq⟩)))
      · have hl3 : carry q 3 = 1 := by omega
        rw [hl3] at he3 hl4eq
        have hq3 : q 3 = 6 := by omega
        have hl4 : carry q 4 = 0 := by omega
        have hh4eq : carry q (L-4) = 1 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨ha2, ha3, hnine, hq3, hl3, hl4, hh3eq, hh4eq⟩))))
  · obtain ⟨ha2, _, ha3, _, _⟩ := hafourteen
    have hq2 : q 2 = 6 := by omega
    have hl3 : carry q 3 = 0 := by omega
    rw [hl3] at he3 hl4eq
    have hh3eq : carry q (L-3) = 1 := by omega
    have hq3 : q 3 = 17 := by omega
    have hl4 : carry q 4 = 1 := by omega
    have hh4eq : carry q (L-4) = 0 := by omega
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨ha2, ha3, hq2, hq3, hl3, hl4, hh3eq, hh4eq⟩))))

theorem two_incoming_ten_five_nine_nine_cases
    (b a : Nat → Nat) (B A : Nat)
    (hb : Admissible B b) (ha : Admissible A a)
    (hBA : nextWidth b B = A)
    (hba : ∀ i, i < A → nextColumns b B i = a i)
    (hW : 4 ≤ nextWidth a A)
    (h0 : nextColumns a A 0 = 10)
    (h1 : nextColumns a A 1 = 5)
    (h2 : nextColumns a A 2 = 9)
    (h3 : nextColumns a A 3 = 9) :
    TwoIncomingCases b a B A := by
  have hfirst := nearest_all_clock_profile a A ha hW h0 h1 h2 h3
  rcases hfirst with ⟨haG, haP⟩ | ⟨haNG, haP⟩
  · exact Or.inl ⟨haG, haP⟩
  · have hcopy := haP
    rcases hcopy with ⟨hA, ha0, ha1, _⟩
    have hb0out := (hba 0 (by omega)).trans ha0
    have hb1out := (hba 1 (by omega)).trans ha1
    have hbound := carry_bounded b B hb.2.2.1 B (Nat.le_refl B)
    have hclock : carry b B = 0 ∨ carry b B = 1 := by omega
    have hbNG : carry b B = 0 := by
      rcases hclock with hbNG | hbG
      · exact hbNG
      · have hwidth : B+1 = A := by
          simpa only [nextWidth, hbG, Nat.one_ne_zero, if_false] using hBA
        exact False.elim (growing_five_two_impossible
          b B hb (by omega) hbG hb0out hb1out)
    have hwidth : B = A := by simpa [nextWidth, hbNG] using hBA
    have hsecond := second_nongrowing_profile b a B A hb (by omega)
      hbNG haP hb0out hb1out (hba 2 (by omega)) (hba 3 (by omega))
    exact Or.inr ⟨haNG, hbNG, hwidth, haP, hsecond⟩

#print axioms two_incoming_ten_five_nine_nine_cases

end P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineIncomingCases
