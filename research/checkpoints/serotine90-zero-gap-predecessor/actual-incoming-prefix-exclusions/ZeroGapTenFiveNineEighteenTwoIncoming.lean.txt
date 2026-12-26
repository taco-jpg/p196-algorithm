import P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes
import P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth

/-!
SOURCE_ONLY_NATIVE_PENDING.
Two actual nongrowing four-column implications, followed by both-clock
composition and a SAME-canonical two-step numerical attachment.
The only target width assumption is four active paired columns.
The growing source-width3 boundary is handled by actual columnSum symmetry.
No target census, fixed-row witness, additional history premise, or P196
palindrome-avoidance conclusion is used.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineEighteenTwoIncoming

open DecimalDigits FoldedDecimal Lychrel196
open P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes
open P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

private theorem scalar_zero_one_eighteen_impossible
    (x h : Nat) (hx : x ≤ 18) (hh : h ≤ 1)
    (hr : (x + h) / 10 = 1)
    (he : x % 10 + (x + h) % 10 = 18) :
    False := by
  omega

private theorem actual_nongrowing_cell
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L)
    (hNG : carry q L = 0) :
    q i ≤ 18 ∧
    carry q (L - 1 - i) ≤ 1 ∧
    (q i + carry q (L - 1 - i)) / 10 = carry q (L - i) ∧
    (q i + carry q i) % 10 +
      (q i + carry q (L - 1 - i)) % 10 = nextColumns q L i := by
  refine ⟨hq.2.2.1 i hi, ?_, ?_, ?_⟩
  · exact carry_bounded q L hq.2.2.1 (L - 1 - i) (by omega)
  · exact (folded_carry_transition q L i hi hq.2.2.2.1).2.symm
  · exact (folded_emission_no_overflow q L i hi hq.2.2.2.1 hNG).symm

theorem nongrowing_ten_five_nine_eighteen_forces_five_two_fourteen_eighteen
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 4 ≤ L)
    (hNG : carry q L = 0)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 5)
    (h2 : nextColumns q L 2 = 9)
    (h3 : nextColumns q L 3 = 18) :
    q 0 = 5 ∧ q 1 = 2 ∧ q 2 = 14 ∧ q 3 = 18 := by
  have hl0 : carry q 0 = 0 := rfl
  obtain ⟨hb0, hh1, ht0, he0⟩ := actual_nongrowing_cell q L 0 hq hq.1 hNG
  simp only [Nat.sub_zero] at hh1 ht0 he0
  rw [hNG] at ht0
  rw [hl0, Nat.add_zero, h0] at he0
  have hq0 : q 0 = 5 := by omega
  have hh1eq : carry q (L - 1) = 0 := by omega
  have hl1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hq0, hl0]
  have hi1 : 1 < L := by omega
  have ix1 : L - 1 - 1 = L - 2 := by omega
  obtain ⟨hb1, hh2, ht1, he1⟩ := actual_nongrowing_cell q L 1 hq hi1 hNG
  simp only [ix1] at hh2 ht1 he1
  rw [hh1eq] at ht1
  rw [hl1, Nat.add_zero, h1] at he1
  have hq1 : q 1 = 2 := by omega
  have hh2eq : carry q (L - 2) = 1 := by omega
  have hl2 : carry q 2 = 0 := by
    change (q 1 + carry q 1) / 10 = 0
    rw [hq1, hl1]
  have hi2 : 2 < L := by omega
  have ix2 : L - 1 - 2 = L - 3 := by omega
  obtain ⟨hb2, hh3, ht2, he2⟩ := actual_nongrowing_cell q L 2 hq hi2 hNG
  simp only [ix2] at hh3 ht2 he2
  rw [hh2eq] at ht2
  rw [hl2, Nat.add_zero, h2] at he2
  have hq2 : q 2 = 9 ∨ q 2 = 14 := by omega
  have hh3eq : carry q (L - 3) = 1 := by omega
  have hi3 : 3 < L := by omega
  have ix3 : L - 1 - 3 = L - 4 := by omega
  obtain ⟨hb3, hh4, ht3, he3⟩ := actual_nongrowing_cell q L 3 hq hi3 hNG
  simp only [ix3] at hh4 ht3 he3
  rw [hh3eq] at ht3
  rw [h3] at he3
  rcases hq2 with h29 | h214
  · have hl3 : carry q 3 = 0 := by
      change (q 2 + carry q 2) / 10 = 0
      rw [h29, hl2]
    simp only [hl3, Nat.add_zero] at he3
    exact False.elim
      (scalar_zero_one_eighteen_impossible (q 3) (carry q (L - 4)) hb3 hh4 ht3 he3)
  · have hl3 : carry q 3 = 1 := by
      change (q 2 + carry q 2) / 10 = 1
      rw [h214, hl2]
    rw [hl3] at he3
    have hq3 : q 3 = 18 := by omega
    exact ⟨hq0, hq1, h214, hq3⟩

theorem nongrowing_five_two_fourteen_eighteen_impossible
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hL : 4 ≤ L)
    (hNG : carry q L = 0)
    (h0 : nextColumns q L 0 = 5)
    (h1 : nextColumns q L 1 = 2)
    (h2 : nextColumns q L 2 = 14)
    (h3 : nextColumns q L 3 = 18) :
    False := by
  have hl0 : carry q 0 = 0 := rfl
  obtain ⟨hb0, hh1, ht0, he0⟩ := actual_nongrowing_cell q L 0 hq hq.1 hNG
  simp only [Nat.sub_zero] at hh1 ht0 he0
  rw [hNG] at ht0
  rw [hl0, Nat.add_zero, h0] at he0
  have hq0 : q 0 = 2 := by omega
  have hh1eq : carry q (L - 1) = 1 := by omega
  have hl1 : carry q 1 = 0 := by
    change (q 0 + carry q 0) / 10 = 0
    rw [hq0, hl0]
  have hi1 : 1 < L := by omega
  have ix1 : L - 1 - 1 = L - 2 := by omega
  obtain ⟨hb1, hh2, ht1, he1⟩ := actual_nongrowing_cell q L 1 hq hi1 hNG
  simp only [ix1] at hh2 ht1 he1
  rw [hh1eq] at ht1
  rw [hl1, Nat.add_zero, h1] at he1
  have hq1 : q 1 = 11 := by omega
  have hh2eq : carry q (L - 2) = 0 := by omega
  have hl2 : carry q 2 = 1 := by
    change (q 1 + carry q 1) / 10 = 1
    rw [hq1, hl1]
  have hi2 : 2 < L := by omega
  have ix2 : L - 1 - 2 = L - 3 := by omega
  obtain ⟨hb2, hh3, ht2, he2⟩ := actual_nongrowing_cell q L 2 hq hi2 hNG
  simp only [ix2] at hh3 ht2 he2
  rw [hh2eq] at ht2
  rw [hl2, h2] at he2
  have hq2 : q 2 = 6 := by omega
  have hh3eq : carry q (L - 3) = 1 := by omega
  have hl3 : carry q 3 = 0 := by
    change (q 2 + carry q 2) / 10 = 0
    rw [hq2, hl2]
  have hi3 : 3 < L := by omega
  have ix3 : L - 1 - 3 = L - 4 := by omega
  obtain ⟨hb3, hh4, ht3, he3⟩ := actual_nongrowing_cell q L 3 hq hi3 hNG
  simp only [ix3] at hh4 ht3 he3
  rw [hh3eq] at ht3
  rw [hl3, Nat.add_zero, h3] at he3
  exact scalar_zero_one_eighteen_impossible
    (q 3) (carry q (L - 4)) hb3 hh4 ht3 he3

theorem all_clock_five_two_fourteen_eighteen_impossible
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 5)
    (h1 : nextColumns q L 1 = 2)
    (h2 : nextColumns q L 2 = 14)
    (h3 : nextColumns q L 3 = 18) :
    False := by
  have hb := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  have hc : carry q L = 0 ∨ carry q L = 1 := by omega
  rcases hc with hNG | hG
  · have hL : 4 ≤ L := by
      simpa [nextWidth, hNG] using hW
    exact nongrowing_five_two_fourteen_eighteen_impossible
      q L hq hL hNG h0 h1 h2 h3
  · have hWL : 4 ≤ L + 1 := by
      simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW
    exact growing_five_two_impossible q L hq (by omega) hG h0 h1

theorem all_clock_ten_five_nine_eighteen_forces_nongrowing_five_two_fourteen_eighteen
    (q : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hW : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 10)
    (h1 : nextColumns q L 1 = 5)
    (h2 : nextColumns q L 2 = 9)
    (h3 : nextColumns q L 3 = 18) :
    carry q L = 0 ∧ q 0 = 5 ∧ q 1 = 2 ∧ q 2 = 14 ∧ q 3 = 18 := by
  have hb := carry_bounded q L hq.2.2.1 L (Nat.le_refl L)
  have hc : carry q L = 0 ∨ carry q L = 1 := by omega
  rcases hc with hNG | hG
  · have hL : 4 ≤ L := by
      simpa [nextWidth, hNG] using hW
    exact ⟨hNG, nongrowing_ten_five_nine_eighteen_forces_five_two_fourteen_eighteen
      q L hq hL hNG h0 h1 h2 h3⟩
  · have hWL : 4 ≤ L + 1 := by
      simpa only [nextWidth, hG, Nat.one_ne_zero, if_false] using hW
    by_cases hL : 4 ≤ L
    · have hprefix := growing_outer_ten_eight_prefix_restriction
        q L hq hL hG h0 (Or.inl h1) (Or.inr h2) (Or.inr h3)
      have h39 := hprefix.2.2.1
      omega
    · have hL3 : L = 3 := by omega
      have hmirrorIndex : L + 1 - 1 - 0 = 3 := by omega
      have hmirror := columnSum_symmetric (extended q L) (L + 1) 0 (by omega)
      have heq : nextColumns q L 0 = nextColumns q L 3 := by
        simpa only [nextColumns, hG, Nat.one_ne_zero, if_false, hmirrorIndex]
          using hmirror
      omega

private theorem canonical_step_pair_predecessor
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (step n) d L) :
    ∃ a V, Canonical n a V ∧
      Admissible V (columnSum a V) ∧
      nextWidth (columnSum a V) V = L ∧
      (∀ i, i < L → columnSum d L i =
        nextColumns (columnSum a V) V i) := by
  obtain ⟨a, V, ha⟩ := DecimalDigits.canonical_exists n hn
  have hv : Admissible V (columnSum a V) :=
    NormalizationBridge.canonical_admissible n a V ha
  obtain ⟨e, he, hrep⟩ := FoldedDecimal.representation_next
    n a (columnSum a V) V ha (fun _ _ => rfl)
  have hW : nextWidth (columnSum a V) V = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (step n) e (nextWidth (columnSum a V) V) he).symm.trans
        (DecimalQuantitativeMass.decimalLength_of_canonical (step n) d L hd)
  rw [hW] at he hrep
  have hsame : ∀ i, i < L → columnSum d L i = columnSum e L i :=
    (ReverseAddInverse.same_width_step_eq_iff_pair_sums
      (step n) (step n) d e L hd he).mp rfl
  have hjoin : ∀ i, i < L → columnSum d L i =
      nextColumns (columnSum a V) V i := by
    intro i hi
    exact (hsame i hi).trans (hrep i hi)
  exact ⟨a, V, ha, hv, hW, hjoin⟩

theorem two_reverse_add_ten_five_nine_eighteen_impossible
    (n : Nat) (d : Nat → Nat) (L : Nat)
    (hn : 0 < n) (hd : Canonical (step (step n)) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10) (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 9) (h3 : columnSum d L 3 = 18) :
    False := by
  have hn1 : 0 < step n := by
    simpa only [Lychrel196.orbit] using DecimalDigits.orbit_positive n hn 1
  obtain ⟨a, V, ha, hv, hW, hjoin⟩ :=
    canonical_step_pair_predecessor (step n) d L hn1 hd
  obtain ⟨hNG, hq0, hq1, hq2, hq3⟩ :=
    all_clock_ten_five_nine_eighteen_forces_nongrowing_five_two_fourteen_eighteen
      (columnSum a V) V hv (by omega)
      ((hjoin 0 (by omega)).symm.trans h0)
      ((hjoin 1 (by omega)).symm.trans h1)
      ((hjoin 2 (by omega)).symm.trans h2)
      ((hjoin 3 (by omega)).symm.trans h3)
  have hVL : V = L := by
    simpa [nextWidth, hNG] using hW
  have hV : 4 ≤ V := by omega
  obtain ⟨b, U, hb, hu, hU, hprior⟩ :=
    canonical_step_pair_predecessor n a V hn ha
  exact all_clock_five_two_fourteen_eighteen_impossible
    (columnSum b U) U hu (by omega)
    ((hprior 0 (by omega)).symm.trans hq0)
    ((hprior 1 (by omega)).symm.trans hq1)
    ((hprior 2 (by omega)).symm.trans hq2)
    ((hprior 3 (by omega)).symm.trans hq3)

theorem actual196_ten_five_nine_eighteen_impossible
    (k : Nat) (d : Nat → Nat) (L : Nat)
    (hk : 2 ≤ k) (hd : Canonical (orbit 196 k) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 10) (h1 : columnSum d L 1 = 5)
    (h2 : columnSum d L 2 = 9) (h3 : columnSum d L 3 = 18) :
    False := by
  cases k with
  | zero => omega
  | succ k =>
      cases k with
      | zero => omega
      | succ k =>
          have hn : 0 < orbit 196 k :=
            DecimalDigits.orbit_positive 196 (by decide) k
          have hd' : Canonical (step (step (orbit 196 k))) d L := by
            simpa only [Lychrel196.orbit] using hd
          exact two_reverse_add_ten_five_nine_eighteen_impossible
            (orbit 196 k) d L hn hd' hL h0 h1 h2 h3

#print axioms nongrowing_ten_five_nine_eighteen_forces_five_two_fourteen_eighteen
#print axioms nongrowing_five_two_fourteen_eighteen_impossible
#print axioms all_clock_five_two_fourteen_eighteen_impossible
#print axioms all_clock_ten_five_nine_eighteen_forces_nongrowing_five_two_fourteen_eighteen
#print axioms two_reverse_add_ten_five_nine_eighteen_impossible
#print axioms actual196_ten_five_nine_eighteen_impossible

end P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineEighteenTwoIncoming
