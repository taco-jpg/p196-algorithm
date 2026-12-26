import P196.Direct196Overflow.AZeroZeroOneNineExit

/-!
The original nongrowing row supplies a full-width stopping boundary.
Symmetry and final carry0 force the first coefficient below10, hence
the high carry at the last column is0. A SAME G01 run of nines cannot
reach that column. No folded-centre bound is assumed.
-/
namespace Direct196Overflow.AZeroZeroOneFullExit
open DecimalDigits FoldedDecimal Agent107.FoldedTransducer
open Direct196Overflow.AZeroZeroOneNineExit
set_option autoImplicit false
set_option Elab.async false

/-- The last original column of an admissible nongrowing row has high0. -/
theorem actual_nongrowth_last_high_zero
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hc : DecimalDigits.carry q L = 0) :
    (actualState L q (L-1)).high = 0 := by
  have positive : 0 < L := ha.1
  have symmetry : q 0 = q (L-1) := by
    simpa only [Nat.sub_zero] using ha.2.2.2.1 0 positive
  have last : (q (L-1)+DecimalDigits.carry q (L-1))/10 = 0 := by
    have ix : (L-1)+1 = L := by omega
    have value : DecimalDigits.carry q ((L-1)+1) = 0 := by
      simpa only [ix] using hc
    exact value
  have first_bound : q 0 < 10 := by omega
  have first_carry : DecimalDigits.carry q 1 = 0 := by
    change (q 0+0)/10 = 0
    simpa only [Nat.add_zero] using Nat.div_eq_of_lt first_bound
  have ix : L-(L-1) = 1 := by omega
  change DecimalDigits.carry q (L-(L-1)) = 0
  simpa only [ix] using first_carry

/-- A SAME G01 first exit before the last source column; the starting fit is derived. -/
theorem actual_first_zero_one_full_exit
    (q : Nat → Nat) (L j : Nat)
    (ha : Admissible L q) (hc : DecimalDigits.carry q L = 0)
    (hl : (actualState L q j).low = 0)
    (hh : (actualState L q j).high = 1) :
    ∃ k, j ≤ k ∧ k < L-1 ∧
      (actualState L q k).low = 0 ∧
      (actualState L q k).high = 1 ∧
      q k ≠ 9 ∧ ∀ i, j ≤ i → i < k → q i = 9 := by
  have hj : j < L := by
    by_cases fit : j < L
    · exact fit
    · have ix : L-j = 0 := by omega
      have impossible : DecimalDigits.carry q (L-j) = 1 := hh
      rw [ix] at impossible
      change (0 : Nat) = 1 at impossible
      omega
  have last_high := actual_nongrowth_last_high_zero q L ha hc
  have initial : j < L-1 := by
    by_cases below : j < L-1
    · exact below
    · have same : j = L-1 := by omega
      have zero : (actualState L q j).high = 0 := by
        simpa only [same] using last_high
      omega
  have aux : ∀ n, ∀ start, L-1-start = n → start < L-1 →
      (actualState L q start).low = 0 →
      (actualState L q start).high = 1 →
      ∃ k, start ≤ k ∧ k < L-1 ∧
        (actualState L q k).low = 0 ∧
        (actualState L q k).high = 1 ∧
        q k ≠ 9 ∧ ∀ i, start ≤ i → i < k → q i = 9 := by
    intro n
    induction n with
    | zero =>
      intro start distance bound _low _high
      have impossible : False := by omega
      exact impossible.elim
    | succ n ih =>
      intro start distance bound low high
      by_cases nine : q start = 9
      · obtain ⟨nl,nh⟩ := nine_next_ports_zero_one q L start ha (by omega)
          low high nine
        have next_bound : start+1 < L-1 := by
          by_cases below : start+1 < L-1
          · exact below
          · have same : start+1 = L-1 := by omega
            have zero : (actualState L q (start+1)).high = 0 := by
              simpa only [same] using last_high
            omega
        have next_distance : L-1-(start+1) = n := by omega
        obtain ⟨k,lower,upper,kl,kh,kn,hOriginalPrefix⟩ :=
          ih (start+1) next_distance next_bound nl nh
        refine ⟨k,by omega,upper,kl,kh,kn,?_⟩
        intro i il iu
        by_cases same : i = start
        · simpa only [same] using nine
        · exact hOriginalPrefix i (by omega) iu
      · refine ⟨start,Nat.le_refl _,bound,low,high,nine,?_⟩
        intro i il iu
        have impossible : False := by omega
        exact impossible.elim
  exact aux (L-1-j) j rfl initial hl hh

#print axioms actual_nongrowth_last_high_zero
#print axioms actual_first_zero_one_full_exit
end Direct196Overflow.AZeroZeroOneFullExit
