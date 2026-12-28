import ExistingNeutralBandRunSupplier
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem literal_band_mirror (q : Nat → Nat) (L a b s : Nat) (ha : Admissible L q)
    (hb : b ≤ L) (hr : ∀ i, a ≤ i → i < b → q i = s) :
    ∀ i, L - b ≤ i → i < L - a → q i = s := by
  exact PaperBandBudgets.band_mirror q L a b s ha hb hr

theorem literal_band_carry (q : Nat → Nat) (L a b s : Nat) (ha : Admissible L q)
    (hab : a < b) (hb : b ≤ L) (hr : ∀ j, a ≤ j → j < b → q j = s)
    (i : Nat) (hi : a < i) (hj : i ≤ b) :
    carry q i = (s + carry q a) / 10 := by
  exact PaperBandBudgets.band_carry q L a b s ha hab hb hr i hi hj

theorem literal_nine_run_no_overflow (q : Nat → Nat) (L a b : Nat)
    (ha : Admissible L q) (hab : a < b) (hb : b ≤ L)
    (hr : ∀ i, a ≤ i → i < b → q i = 9) (hg : carry q L = 0) :
    ∀ i, a ≤ i → i < b →
      nextColumns q L i = 9 * (2 - carry q a - carry q (L - b)) := by
  exact PaperBandBudgets.nine_run_no_overflow q L a b ha hab hb hr hg

theorem literal_band_equivalence (q : Nat → Nat) (a b s : Nat) :
    PaperBandBudgets.Band q a b s ↔ (∀ i, a ≤ i → i < b → q i = s) := Iff.rfl

#print axioms literal_band_mirror
#print axioms literal_band_carry
#print axioms literal_nine_run_no_overflow
#print axioms literal_band_equivalence
