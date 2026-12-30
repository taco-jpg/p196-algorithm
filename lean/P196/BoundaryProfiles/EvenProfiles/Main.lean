import P196.SevenColumnCertificates.Common.PalindromeBridge

/-!
# Even profiles in the ordinary decimal reverse-and-add map

REPORT_207 Theorems 207.3--207.4 and REPORT_220 Theorem 5, including
the actual width choice and canonical integer representations. A profile
here contains every symmetric digit-pair sum, including a doubled middle
digit at odd width. It is not just a selected bulk or a bounded prefix.
-/

namespace PaperEvenProfiles

open DecimalDigits FoldedDecimal Lychrel196

def AllEven (q : Nat → Nat) (L : Nat) : Prop :=
  ∀ i, i < L → q i % 2 = 0

def NextEven (q : Nat → Nat) (L : Nat) : Prop :=
  AllEven (nextColumns q L) (nextWidth q L)

/-- No-overflow successor parity detects equality of the two actual
output digits at the corresponding reflected positions. -/
theorem next_column_even_iff (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hq : ∀ j, j < L → q j ≤ 18)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    nextColumns q L i % 2 = 0 ↔
      output q i = output q (L - 1 - i) := by
  have hci := carry_bounded q L hq i (by omega)
  have hcj := carry_bounded q L hq (L - 1 - i) (by omega)
  have hei := column_equation q i
  have hej := column_equation q (L - 1 - i)
  have hsym := hs i hi
  simp only [nextColumns, hc, if_true, columnSum, reflected]
  constructor
  · intro heven
    have heq : carry q i = carry q (L - 1 - i) := by omega
    simp only [output, hsym, heq]
  · intro heq
    omega

theorem next_even_no_overflow_iff (q : Nat → Nat) (L : Nat)
    (hq : ∀ j, j < L → q j ≤ 18)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0) :
    NextEven q L ↔
      ∀ i, i < L → output q i = output q (L - 1 - i) := by
  simp only [NextEven, AllEven, nextWidth, hc, if_true]
  exact forall_congr' fun i => forall_congr' fun hi =>
    next_column_even_iff q L i hi hq hs hc

/-- The outer coefficient reverses parity whenever a carry is appended. -/
theorem overflow_outer_parity (q : Nat → Nat) (L : Nat)
    (hL : 0 < L) (hc : carry q L = 1) :
    nextColumns q L 0 % 2 = (q 0 + 1) % 2 := by
  have h := next_column_overflow_outer q L hL hc
  omega

theorem consecutive_even_no_overflow (q : Nat → Nat) (L : Nat)
    (hL : 0 < L) (hq : ∀ j, j < L → q j ≤ 18)
    (he : AllEven q L) (hne : NextEven q L) :
    carry q L = 0 := by
  have hbound := carry_bounded q L hq L (by omega)
  by_cases hc : carry q L = 0
  · exact hc
  · have hc1 : carry q L = 1 := by omega
    have he0 := he 0 hL
    have hn0 := hne 0 (by simp [nextWidth, hc])
    have hp := overflow_outer_parity q L hL hc1
    omega

/-- Canonical input representations are linked to the ordinary integer
step, rather than an abstract profile transition alone. -/
theorem next_even_no_overflow_iff_palindrome (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hc : carry (columnSum d L) L = 0) :
    NextEven (columnSum d L) L ↔ Palindrome (step n) := by
  have hout := canonical_next_no_overflow n d L hcan hc
  rw [next_even_no_overflow_iff _ _ (columnSum_bounded d L hcan.2.1)
    (columnSum_symmetric d L) hc]
  rw [← hout.2.2.2]
  exact (palindrome_value_iff _ _ hout.2.1 (Or.inr hout.2.2.1)).symm

theorem consecutive_even_palindrome (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (he : AllEven (columnSum d L) L)
    (hne : NextEven (columnSum d L) L) :
    Palindrome (step n) := by
  have hc := consecutive_even_no_overflow _ _ hcan.1
    (columnSum_bounded d L hcan.2.1) he hne
  exact (next_even_no_overflow_iff_palindrome n d L hcan hc).mp hne

/-- An ordinary integer has an even profile when its complete canonical
column-sum word is even. Canonical uniqueness makes the choice irrelevant. -/
def EvenProfile (n : Nat) : Prop :=
  ∃ d L, Canonical n d L ∧ AllEven (columnSum d L) L

theorem evenProfile_iff (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) :
    EvenProfile n ↔ AllEven (columnSum d L) L := by
  constructor
  · rintro ⟨e, W, he, hp⟩
    obtain ⟨hw, hd⟩ := SevenColumnKernel.PalindromeBridge.canonical_unique hcan he
    subst W
    intro i hi
    have hdi := hd i hi
    have hdj := hd (L - 1 - i) (by omega)
    simpa only [columnSum, reflected, hdi, hdj] using hp i hi
  · intro he
    exact ⟨d, L, hcan, he⟩

theorem next_even_iff_evenProfile_step (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) :
    NextEven (columnSum d L) L ↔ EvenProfile (step n) := by
  rcases actual_overflow_cases d L hcan.2.1 with hc | hc
  · have hnext := canonical_next_no_overflow n d L hcan hc
    simpa only [NextEven, AllEven, nextWidth, nextColumns, hc, if_true] using
      (evenProfile_iff _ _ _ hnext).symm
  · have hnext := canonical_next_overflow n d L hcan hc
    simpa only [NextEven, AllEven, nextWidth, nextColumns, hc,
      Nat.one_ne_zero, if_false] using (evenProfile_iff _ _ _ hnext).symm

theorem palindrome_evenProfile (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hp : Palindrome n) : EvenProfile n := by
  refine (evenProfile_iff n d L hcan).mpr ?_
  rw [← hcan.2.2.2] at hp
  have hs := (palindrome_value_iff d L hcan.2.1 (Or.inr hcan.2.2.1)).mp hp
  intro i hi
  have hsym := hs i hi
  simp only [columnSum, reflected]
  omega

/-- REPORT_207 207.4 as a statement solely about ordinary integers. -/
theorem consecutive_even_profiles (n : Nat)
    (he : EvenProfile n) (hne : EvenProfile (step n)) :
    Palindrome (step n) := by
  obtain ⟨d, L, hcan, hq⟩ := he
  exact consecutive_even_palindrome n d L hcan hq
    ((next_even_iff_evenProfile_step n d L hcan).mpr hne)

theorem even_successor_iff_palindrome (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (he : AllEven (columnSum d L) L) :
    EvenProfile (step n) ↔ Palindrome (step n) := by
  constructor
  · intro hn
    exact consecutive_even_profiles n ⟨d, L, hcan, he⟩ hn
  · intro hp
    rcases actual_overflow_cases d L hcan.2.1 with hc | hc
    · exact palindrome_evenProfile _ _ _ (canonical_next_no_overflow n d L hcan hc) hp
    · exact palindrome_evenProfile _ _ _ (canonical_next_overflow n d L hcan hc) hp

/-- REPORT_220 Theorem 5: an even complete source profile has an even
successor exactly when all its coefficients are at most eight. -/
theorem even_successor_iff_small (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (he : AllEven (columnSum d L) L) :
    EvenProfile (step n) ↔ ∀ i, i < L → columnSum d L i ≤ 8 := by
  rw [even_successor_iff_palindrome n d L hcan he, ← hcan.2.2.2]
  rw [step_palindrome_iff d L hcan.1 hcan.2.1 hcan.2.2.1]
  constructor
  · intro h
    rcases h with hsmall | hlarge
    · intro i hi
      have hs := hsmall i hi
      have hp := he i hi
      omega
    · have hp := he 0 hcan.1
      omega
  · intro hsmall
    exact Or.inl (fun i hi => Nat.le_trans (hsmall i hi) (by decide))

/-- An even successor of a nonpalindromic output requires overflow and
one of precisely five possible exterior input coefficients. -/
theorem nonpal_even_predecessor (n : Nat) (d : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L) (hnp : ¬ Palindrome (step n))
    (he : EvenProfile (step n)) :
    carry (columnSum d L) L = 1 ∧
    (columnSum d L 0 = 9 ∨ columnSum d L 0 = 11 ∨
      columnSum d L 0 = 13 ∨ columnSum d L 0 = 15 ∨ columnSum d L 0 = 17) ∧
    (columnSum d L 0 = 9 → carry (columnSum d L) (L - 1) = 1) := by
  let q := columnSum d L
  have hq : ∀ i, i < L → q i ≤ 18 := columnSum_bounded d L hcan.2.1
  have hne : NextEven q L := (next_even_iff_evenProfile_step n d L hcan).mpr he
  have hc : carry q L = 1 := by
    rcases actual_overflow_cases d L hcan.2.1 with hc | hc
    · exact False.elim (hnp ((next_even_no_overflow_iff_palindrome n d L hcan hc).mp hne))
    · exact hc
  have houter := hne 0 (by simp [nextWidth, hc])
  have hparity := overflow_outer_parity q L hcan.1 hc
  have hbound := hq 0 hcan.1
  have hlast := column_equation q (L - 1)
  have hindex : L - 1 + 1 = L := by have := hcan.1; omega
  have hsym : q 0 = q (L - 1) := by
    simpa using columnSum_symmetric d L 0 hcan.1
  have hbit := carry_bounded q L hq (L - 1) (by omega)
  rw [hindex, hc, ← hsym] at hlast
  change carry q L = 1 ∧
    (q 0 = 9 ∨ q 0 = 11 ∨ q 0 = 13 ∨ q 0 = 15 ∨ q 0 = 17) ∧
    (q 0 = 9 → carry q (L - 1) = 1)
  refine ⟨hc, ?_, ?_⟩
  · omega
  · intro h9
    change carry q (L - 1) = 1
    omega

theorem orbit_consecutive_even (n t : Nat)
    (he : EvenProfile (orbit n t)) (hne : EvenProfile (orbit n (t + 1))) :
    Palindrome (orbit n (t + 1)) :=
  consecutive_even_profiles (orbit n t) he hne

theorem lychrel_no_adjacent_even (n : Nat) (h : IsLychrel n) (t : Nat) :
    ¬ (EvenProfile (orbit n t) ∧ EvenProfile (orbit n (t + 1))) := by
  rintro ⟨he, hne⟩
  exact h (t + 1) (orbit_consecutive_even n t he hne)

/-- The necessary overflow is an actual one-digit increase in the
canonical decimal length of the ordinary integer. -/
theorem even_target_length_growth (n : Nat) (hn : 0 < n)
    (hnp : ¬ Palindrome (step n)) (he : EvenProfile (step n)) :
    DecimalQuantitativeMass.decimalLength (step n) =
      DecimalQuantitativeMass.decimalLength n + 1 := by
  obtain ⟨d, L, hcan⟩ := canonical_exists n hn
  have hc := (nonpal_even_predecessor n d L hcan hnp he).1
  have hnext := canonical_next_overflow n d L hcan hc
  rw [DecimalQuantitativeMass.decimalLength_of_canonical n d L hcan,
    DecimalQuantitativeMass.decimalLength_of_canonical _ _ _ hnext]

theorem orbit_even_target_length_growth (n : Nat) (hn : 0 < n) (t : Nat)
    (hnp : ¬ Palindrome (orbit n (t + 1)))
    (he : EvenProfile (orbit n (t + 1))) :
    DecimalQuantitativeMass.decimalLength (orbit n (t + 1)) =
      DecimalQuantitativeMass.decimalLength (orbit n t) + 1 :=
  even_target_length_growth (orbit n t) (orbit_positive n hn t) hnp he

end PaperEvenProfiles
