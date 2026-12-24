import P196.X07FiveReturnFullGauge.Source
import P196.X07GuardBridge.Guard

/-!
# Actual quotient width of every literal T5 source realization

The proof keeps arbitrary bounded source digits and uses only their first
literal signed difference. The remaining signed word is supplied by the
root's existing Realizes predicate; it is not reconstructed here.
-/

namespace X07FiveReturnFullGauge

open Agent120.Neutral PaperX07Renewal PaperX07PalindromicSources
open DecimalQuantitativeMass

/-- A positive first signed difference forces the leading complement digit
below nine. For signed head one, the complement quotient is therefore
strictly above the preceding decimal power and below the next one. -/
theorem complement_interval_of_signed_head (A : List Nat)
    (ha : ∀ a ∈ A, a < 10)
    (hhead : (signedDifferences A).head? = some 1) :
    0 < A.length ∧
      10 ^ (A.length - 1) < 10 ^ A.length - val 10 A ∧
      10 ^ A.length - val 10 A < 10 ^ A.length := by
  cases A with
  | nil => simp [signedDifferences] at hhead
  | cons a tail =>
    have ha0 : a < 10 := ha a (by simp)
    cases hrev : (a :: tail).reverse with
    | nil =>
      have hl := congrArg List.length hrev
      simp only [List.length_reverse, List.length_cons, List.length_nil] at hl
      omega
    | cons b rest =>
      have hdiff : (a : Int) - b = 1 := by
        simpa only [signedDifferences, hrev, List.zipWith_cons_cons,
          List.head?_cons, Option.some.injEq] using hhead
      have haPos : 0 < a := by omega
      have hb : b ≤ 8 := by omega
      have hback : a :: tail = rest.reverse ++ [b] := by
        have he := congrArg List.reverse hrev
        rw [List.reverse_reverse, List.reverse_cons] at he
        exact he
      have hfront : ∀ d ∈ rest.reverse, d < 10 := by
        intro d hd
        apply ha d
        rw [hback]
        exact List.mem_append_left _ hd
      have hfrontValue : val 10 rest.reverse < 10 ^ rest.reverse.length := by
        have he := comp_value rest.reverse hfront
        omega
      have hlen : (a :: tail).length = rest.reverse.length + 1 := by
        rw [hback]
        simp
      have hprev : (a :: tail).length - 1 = rest.reverse.length := by omega
      have hpower : 10 ^ (a :: tail).length = 10 ^ rest.reverse.length * 10 := by
        rw [hlen, Nat.pow_succ]
      have hvalue : val 10 (a :: tail) =
          val 10 rest.reverse + 10 ^ rest.reverse.length * b := by
        rw [hback, val_append]
        simp only [val_cons, val_nil, Nat.mul_zero, Nat.add_zero]
      have hlastBound : 10 ^ rest.reverse.length * b ≤
          10 ^ rest.reverse.length * 8 :=
        Nat.mul_le_mul_left _ hb
      have hvaluePos : 0 < val 10 (a :: tail) := by
        simp only [val_cons]
        omega
      have hlo : 10 ^ ((a :: tail).length - 1) <
          10 ^ (a :: tail).length - val 10 (a :: tail) := by
        rw [hprev, hpower]
        omega
      have hhi : 10 ^ (a :: tail).length - val 10 (a :: tail) <
          10 ^ (a :: tail).length := by
        have hp : 0 < 10 ^ (a :: tail).length := Nat.pow_pos (by decide)
        omega
      exact ⟨by simp, hlo, hhi⟩

/-- Every bounded realization of the complete T5 signed word has a genuine
full-width quotient. A charge or guard hypothesis is unnecessary for these
two numeric bounds. -/
theorem realization_quotient_bounds (n : Nat) (A : List Nat)
    (hA : Realizes n A) :
    10 ^ (n + 4) < gaugeQuotient n A ∧
      gaugeQuotient n A < 10 ^ (n + 5) := by
  have hhead : (signedDifferences A).head? = some 1 := by
    rw [hA.2]
    rfl
  have hb := complement_interval_of_signed_head A hA.1 hhead
  rw [realization_length n A hA] at hb
  have hpred : n + 5 - 1 = n + 4 := by omega
  simpa only [gaugeQuotient, hpred] using hb.2

/-- This uses the original ordinary decimalLength, recovered from its
canonical interval, for the same literal source quotient. -/
theorem realization_quotient_length (n : Nat) (A : List Nat)
    (hA : Realizes n A) :
    decimalLength (gaugeQuotient n A) = n + 5 := by
  have hb := realization_quotient_bounds n A hA
  obtain ⟨d, hd⟩ := ModularAutonomy.canonical_of_pow_bounds
    (gaugeQuotient n A) (n + 5) (by omega)
    (by
      have hpred : n + 5 - 1 = n + 4 := by omega
      simpa only [hpred] using Nat.le_of_lt hb.1)
    hb.2
  exact decimalLength_of_canonical (gaugeQuotient n A) d (n + 5) hd

#print axioms complement_interval_of_signed_head
#print axioms realization_quotient_bounds
#print axioms realization_quotient_length

end X07FiveReturnFullGauge
