import P196.PaperBandBudgets.Reset

/-!
# A physical mod-four obstruction for central odd image components

INACTIVE SOURCE DRAFT. Compilation, replay, and axiom audit are pending.

The source is one complete admissible word with actual terminal carry zero.
All reflected ports are its computed carries. The proof uses the accepted
folded emission, folded transition, and nonnine carry-reset identities.
It does not reprove an image/palindrome equivalence or posit a free path.

The central interval is its own physical reflection. Its coefficients are
odd and different from nine; the preceding image prefix is even. This
restricts that particular image component, not the entire1110 language.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal PaperCompanionRuns

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

private theorem zero_cuts_even_column
    (p : Nat → Nat) (L j : Nat) (hp : Admissible L p)
    (hng : carry p L = 0) (hj : j < L)
    (hlo : carry p j = 0) (hhi : carry p (L - j) = 0)
    (heven : nextColumns p L j % 2 = 0) :
    carry p (j + 1) = 0 ∧ carry p (L - 1 - j) = 0 ∧
      p j ≤ 9 ∧ nextColumns p L j = 2 * p j := by
  have hbit := carry_bounded p L hp.2.2.1 (L - 1 - j) (by omega)
  have htrans := folded_carry_transition p L j hj hp.2.2.2.1
  have hforward := htrans.1
  have hreverse := htrans.2
  rw [hlo, Nat.add_zero] at hforward
  rw [hhi] at hreverse
  have hemit := folded_emission_no_overflow p L j hj hp.2.2.2.1 hng
  rw [hlo, Nat.add_zero] at hemit
  have hback : carry p (L - 1 - j) = 0 := by omega
  have hbound : p j ≤ 9 := by omega
  have hnext : carry p (j + 1) = 0 := by omega
  exact ⟨hnext, hback, hbound, by omega⟩

private theorem odd_image_carry_sum
    (p : Nat → Nat) (L j : Nat) (hp : Admissible L p)
    (hng : carry p L = 0) (hj : j < L)
    (hodd : nextColumns p L j % 2 = 1) :
    carry p j + carry p (L - 1 - j) = 1 := by
  have hlo := carry_bounded p L hp.2.2.1 j (by omega)
  have hhi := carry_bounded p L hp.2.2.1 (L - 1 - j) (by omega)
  have hbound := hp.2.2.1 j hj
  have hemit := folded_emission_no_overflow p L j hj hp.2.2.2.1 hng
  omega

/-- Before the first odd coefficient of a nongrowing image, both original
physical inlet streams are zero and the source prefix halves exactly.
At that first odd position the ports are uniquely oriented as (0,1). -/
theorem first_odd_nongrowth_ports
    (p : Nat → Nat) (L i : Nat) (hp : Admissible L p)
    (hng : carry p L = 0) (hi : i < L)
    (heven : ∀ j, j < i → nextColumns p L j % 2 = 0)
    (hodd : nextColumns p L i % 2 = 1) :
    (∀ j, j < i →
      carry p j = 0 ∧ carry p (L - 1 - j) = 0 ∧
        nextColumns p L j = 2 * p j ∧ p j ≤ 9) ∧
    carry p i = 0 ∧ carry p (L - 1 - i) = 1 ∧
      p i ≤ 8 ∧ nextColumns p L i = 2 * p i + 1 := by
  have hcuts : ∀ j, j ≤ i → carry p j = 0 ∧ carry p (L - j) = 0 := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨rfl, by simpa only [Nat.sub_zero] using hng⟩
    | succ j ih =>
      intro hj
      have hprev := ih (by omega)
      have hstep := zero_cuts_even_column p L j hp hng (by omega)
        hprev.1 hprev.2 (heven j (by omega))
      exact ⟨hstep.1, by
        simpa only [Nat.succ_eq_add_one,
          show L - (j + 1) = L - 1 - j by omega] using hstep.2.1⟩
  constructor
  · intro j hj
    have hprev := hcuts j (by omega)
    have hstep := zero_cuts_even_column p L j hp hng (by omega)
      hprev.1 hprev.2 (heven j hj)
    exact ⟨hprev.1, hstep.2.1, hstep.2.2.2, hstep.2.2.1⟩
  · have hprev := hcuts i (Nat.le_refl i)
    have hsum := odd_image_carry_sum p L i hp hng hi hodd
    have hback : carry p (L - 1 - i) = 1 := by omega
    have hreverse := (folded_carry_transition p L i hi hp.2.2.2.1).2
    rw [hprev.2, hback] at hreverse
    have hbound : p i ≤ 8 := by omega
    have hemit := folded_emission_no_overflow p L i hi hp.2.2.2.1 hng
    rw [hprev.1, hback, Nat.add_zero] at hemit
    exact ⟨hprev.1, hback, hbound, by omega⟩

/-- A first odd component filling the complete central interval, with no
coefficient nine, has length divisible by four.

The same physical reflected cuts are retained. Nonnine source columns
reset both directions to the same carry; odd emissions then give
c(j+2)+c(j)=1. The first-marker ports and source reflection determine the
two endpoint phases. The finite interval need not have a prescribed width.
-/
theorem nongrowth_central_odd_block_mod_four
    (p : Nat → Nat) (L a : Nat)
    (hp : Admissible L p) (hng : carry p L = 0)
    (ha : 2 * a < L)
    (heven : ∀ j, j < a → nextColumns p L j % 2 = 0)
    (hodd : ∀ j, a ≤ j → j < L - a →
      nextColumns p L j % 2 = 1 ∧ nextColumns p L j ≠ 9) :
    (L - 2 * a) % 4 = 0 := by
  have hab : a < L - a := by omega
  have haL : a < L := by omega
  have hfirst := first_odd_nongrowth_ports p L a hp hng haL heven
    (hodd a (Nat.le_refl a) hab).1
  have hstart : carry p a = 0 := hfirst.2.1
  have hsource : p a ≤ 8 := hfirst.2.2.2.1
  have hstartNext : carry p (a + 1) = 0 := by
    change (p a + carry p a) / 10 = 0
    rw [hstart]
    omega
  have hnine : ∀ j, a ≤ j → j < L - a → p j ≠ 9 := by
    intro j haj hjb hnine
    have hjL : j < L := by omega
    have hbits0 := carry_bounded p L hp.2.2.1 j (by omega)
    have hbits1 := carry_bounded p L hp.2.2.1 (L - 1 - j) (by omega)
    have hvalue := folded_emission_no_overflow p L j hjL hp.2.2.2.1 hng
    have hconditions := hodd j haj hjb
    rw [hnine] at hvalue
    omega
  have htwo : ∀ j, a ≤ j → j + 1 < L - a →
      carry p (j + 2) + carry p j = 1 := by
    intro j haj hjb
    have hnextL : j + 1 < L := by omega
    have hnon := hnine (j + 1) (by omega) hjb
    have hlow := carry_reset p L (p (j + 1)) (j + 1) hp
      hnextL rfl hnon
    have hsym := hp.2.2.2.1 (j + 1) hnextL
    have hhigh := carry_reset p L (p (j + 1)) (L - 1 - (j + 1)) hp
      (by omega) hsym.symm hnon
    rw [show j + 1 + 1 = j + 2 by omega] at hlow
    rw [show L - 1 - (j + 1) + 1 = L - 1 - j by omega] at hhigh
    have hsum := odd_image_carry_sum p L j hp hng (by omega)
      (hodd j haj (by omega)).1
    omega
  let n := L - 2 * a
  have hn : 0 < n := by dsimp [n]; omega
  have hwidth : a + n = L - a := by dsimp [n]; omega
  have hphase : ∀ k, k ≤ n → carry p (a + k) = (k / 2) % 2 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst k
        simpa only [Nat.add_zero] using hstart
      · by_cases hk1 : k = 1
        · subst k
          simpa using hstartNext
        · have hrec := htwo (a + (k - 2)) (by omega) (by omega)
          rw [show a + (k - 2) + 2 = a + k by omega] at hrec
          have hprevious := ih (k - 2) (by omega) (by omega)
          rw [hprevious] at hrec
          omega
  have hlastSum := odd_image_carry_sum p L (L - a - 1) hp hng (by omega)
    (hodd (L - a - 1) (by omega) (by omega)).1
  rw [show L - 1 - (L - a - 1) = a by omega, hstart] at hlastSum
  have hlast : carry p (L - a - 1) = 1 := by omega
  have hsymLast := hp.2.2.2.1 (L - a - 1) (by omega)
  rw [show L - 1 - (L - a - 1) = a by omega] at hsymLast
  have hfinalEq := (folded_carry_transition p L (L - a - 1)
    (by omega) hp.2.2.2.1).1
  rw [show L - a - 1 + 1 = L - a by omega, hsymLast, hlast] at hfinalEq
  have hfinal : carry p (L - a) = 0 := by omega
  have hphaseFinal := hphase n (Nat.le_refl n)
  rw [hwidth, hfinal] at hphaseFinal
  have hphaseLast := hphase (n - 1) (by omega)
  rw [show a + (n - 1) = L - a - 1 by omega, hlast] at hphaseLast
  change n % 4 = 0
  omega

#print axioms first_odd_nongrowth_ports
#print axioms nongrowth_central_odd_block_mod_four

end Direct196Nongrowth
