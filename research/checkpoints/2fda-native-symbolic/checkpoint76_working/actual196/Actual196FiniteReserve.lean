import P196.Agent2SaturatedProfile.TemplateStep
import P196.Foundations.LychrelDigitSums

/-!
# A finite reserve budget at an actual 196 orbit state

The existing ordinary exterior-history theorem uses both band inequalities
`2 * T + cut + 2 <= g, h`. This file bounds that sufficient reserve at a
fixed actual 196 orbit state, allowing every template field to vary.

This is a bound on the stated template representation and reserve premises.
It does not bound all possible ordinary observation histories. It does not
exclude a regenerating return certificate, establish an actual 196 entry,
or prove palindrome avoidance. No cap-family hypothesis is assumed.
-/

namespace P196.Actual196FiniteReserve

private theorem digits_length_eq_decimalLength (n : Nat) :
    (Agent109.digits n).length = DecimalQuantitativeMass.decimalLength n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hn : n = 0
      · subst n
        rw [Agent109.digits_zero, List.length_nil,
          DecimalQuantitativeMass.decimalLength_zero]
      · rw [Agent109.digits_pos n hn, List.length_cons]
        rw [DecimalQuantitativeMass.decimalLength]
        simp only [hn, ↓reduceDIte]
        exact congrArg (fun w : Nat => w + 1)
          (ih (n / 10)
            (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide : 1 < 10)))

private theorem template_width
    (n c : Nat) (B I C : List Nat) (g h : Nat)
    (hrep : Agent109.pairWord n = Agent109.template c B I C g h) :
    (Agent109.digits n).length =
      2 * B.length + 2 * I.length + C.length + 2 * g + 2 * h := by
  have hlen := congrArg List.length hrep
  have hpair : (Agent109.pairWord n).length = (Agent109.digits n).length :=
    Agent109.zipAdd_length _ _ (by simp)
  rw [hpair] at hlen
  simp only [Agent109.template, List.length_append, List.length_replicate,
    List.length_reverse] at hlen
  omega

private theorem actual196_width_upper (k : Nat) :
    2 * (Agent109.digits (Lychrel196.orbit 196 k)).length ≤ k + 7 := by
  obtain ⟨d, W, hc, _, hupper⟩ := DecimalWidthGrowth.numeric196_width_bounds k
  have hwidth := DecimalQuantitativeMass.decimalLength_of_canonical
    (Lychrel196.orbit 196 k) d W hc
  rw [← digits_length_eq_decimalLength (Lychrel196.orbit 196 k)] at hwidth
  omega

/-- A fixed actual 196 state can supply the two sufficient history reserves
only when its orbit index pays for the horizon, spatial cutoff, and all
three remaining template words. No phase or coefficient bounds are needed
for this necessary inequality. -/
theorem two_band_entry_time_budget
    (k cut T c : Nat) (B I C : List Nat) (g h : Nat)
    (hrep : Agent109.pairWord (Lychrel196.orbit 196 k) =
      Agent109.template c B I C g h)
    (hg : 2 * T + cut + 2 ≤ g)
    (hh : 2 * T + cut + 2 ≤ h) :
    16 * T + 8 * cut + 4 * B.length + 4 * I.length +
      2 * C.length + 9 ≤ k := by
  have hwidth := template_width (Lychrel196.orbit 196 k) c B I C g h hrep
  have hupper := actual196_width_upper k
  omega

/-- Even allowing the phase, words, and band lengths to be chosen anew for
each horizon, one fixed actual 196 state cannot satisfy these sufficient
two-band reserve premises for every finite horizon. This does not negate
the observation-history conclusion of a different theorem or construction. -/
theorem no_fixed_entry_with_unbounded_two_band_reserve (k cut : Nat) :
    ¬ (∀ T : Nat, ∃ c : Nat, ∃ B I C : List Nat, ∃ g h : Nat,
      Agent109.pairWord (Lychrel196.orbit 196 k) =
        Agent109.template c B I C g h ∧
      2 * T + cut + 2 ≤ g ∧ 2 * T + cut + 2 ≤ h) := by
  intro hall
  obtain ⟨c, B, I, C, g, h, hrep, hg, hh⟩ := hall (k + 1)
  have hbudget := two_band_entry_time_budget k cut (k + 1) c B I C g h hrep hg hh
  omega

#print axioms two_band_entry_time_budget
#print axioms no_fixed_entry_with_unbounded_two_band_reserve

end P196.Actual196FiniteReserve
