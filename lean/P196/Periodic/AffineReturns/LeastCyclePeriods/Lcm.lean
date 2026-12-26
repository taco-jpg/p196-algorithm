import P196.Periodic.AffineReturns.PermutationReturns.Cycles

/-! A finite least-common-multiple fold, including the empty value one. -/

namespace PaperLeastCyclePeriods

def prefixLcm (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => Nat.lcm (prefixLcm f n) (f n)

theorem prefixLcm_dvd_iff (f : Nat → Nat) (n p : Nat) :
    prefixLcm f n ∣ p ↔ ∀ i, i < n → f i ∣ p := by
  induction n with
  | zero => simp [prefixLcm]
  | succ n ih =>
    constructor
    · intro h i hi
      by_cases he : i = n
      · subst i
        exact Nat.dvd_trans (Nat.dvd_lcm_right _ _) h
      · exact ih.mp (Nat.dvd_trans (Nat.dvd_lcm_left _ _) h) i (by omega)
    · intro h
      exact Nat.lcm_dvd (ih.mpr (fun i hi => h i (by omega))) (h n (by omega))

theorem term_dvd_prefixLcm (f : Nat → Nat) (n i : Nat) (hi : i < n) :
    f i ∣ prefixLcm f n :=
  (prefixLcm_dvd_iff f n _).mp (Nat.dvd_refl _) i hi

theorem prefixLcm_positive (f : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → 0 < f i) : 0 < prefixLcm f n := by
  induction n with
  | zero => change 0 < (1 : Nat); decide
  | succ n ih =>
    have hn := ih (fun i hi => h i (by omega))
    have ht := h n (by omega)
    have he := Nat.lcm_ne_zero (show prefixLcm f n ≠ 0 by omega) (show f n ≠ 0 by omega)
    change 0 < Nat.lcm (prefixLcm f n) (f n)
    omega

theorem prefixLcm_least (f : Nat → Nat) (n p : Nat) (hp : 0 < p)
    (h : ∀ i, i < n → f i ∣ p) : prefixLcm f n ≤ p :=
  Nat.le_of_dvd hp ((prefixLcm_dvd_iff f n p).mpr h)

#print axioms prefixLcm_dvd_iff
#print axioms prefixLcm_positive

end PaperLeastCyclePeriods
