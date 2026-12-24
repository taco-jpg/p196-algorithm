import P196.X07FiveReturn.Basic
import P196.PaperX07PalindromicSources.Signed

/-! The complete signed-word fibre of the five-addition bridge.
No condition identifies the realization with the previously chosen digits.
The previously verified orbit is reused after the actual first addition. -/

namespace X07FiveReturnFullGauge

open Agent120.Neutral LatticeBand MultiCounterJunction
open PaperX07Renewal PaperX07PalindromicSources

def reference (n : Nat) : List Nat :=
  [2, 5] ++ List.replicate (n + 1) 0 ++ [0, 1]

def pattern (n : Nat) : List Int :=
  [1, 5] ++ List.replicate (n + 1) 0 ++ [-5, -1]

def Realizes (n : Nat) (A : List Nat) : Prop :=
  (∀ a ∈ A, a < 10) ∧ signedDifferences A = pattern n

def gaugeQuotient (n : Nat) (A : List Nat) : Nat :=
  10 ^ (n + 5) - val 10 A

theorem reference_eq_lowHalf (n : Nat) : reference n = X07FiveReturn.lowHalf n := by
  simp [reference, X07FiveReturn.lowHalf, List.replicate_succ, List.append_assoc]

theorem reference_bounded (n : Nat) : ∀ a ∈ reference n, a < 10 := by
  intro a ha
  simp [reference, List.mem_append, List.mem_replicate] at ha
  omega

theorem reference_signed (n : Nat) : signedDifferences (reference n) = pattern n := by
  unfold signedDifferences reference
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.reverse_replicate, List.append_assoc]
  change List.zipWith (fun a b : Nat => (a : Int) - (b : Int))
    ([2, 5] ++ (List.replicate (n + 1) 0 ++ [0, 1]))
    ([1, 0] ++ (List.replicate (n + 1) 0 ++ [5, 2])) = pattern n
  rw [List.zipWith_append (by decide : ([2, 5] : List Nat).length = [1, 0].length)]
  rw [List.zipWith_append (by rfl : (List.replicate (n+1) (0 : Nat)).length =
    (List.replicate (n+1) (0 : Nat)).length)]
  simp [List.zipWith_replicate, pattern]

theorem reference_digits (n : Nat) :
    reference n ++ comp (reference n) = X07FiveReturn.sourceDigits n := by
  have hc : comp (reference n) = (X07FiveReturn.highHalf n).reverse := by
    simp [reference, comp, X07FiveReturn.highHalf, List.reverse_append,
      List.replicate_succ', List.append_assoc]
  rw [hc, reference_eq_lowHalf]
  rfl

theorem realization_length (n : Nat) (A : List Nat) (hA : Realizes n A) :
    A.length = n + 5 := by
  have h := congrArg List.length hA.2
  simp only [signed_differences_length, pattern, List.length_append,
    List.length_cons, List.length_nil, List.length_replicate] at h
  omega

theorem realization_pairword (n : Nat) (A : List Nat) (hA : Realizes n A) :
    pairs (A ++ comp A) = evalTmpl (X07FiveReturn.row 0) [n] := by
  rw [same_differences_pairword A (reference n) hA.1 (reference_bounded n)
    (hA.2.trans (reference_signed n).symm), reference_digits]
  exact X07FiveReturn.source_pairs n

theorem realization_canonical (n : Nat) (A : List Nat) (hA : Realizes n A) :
    Canonical 10 (A ++ comp A) := by
  have hb : ∀ d ∈ A ++ comp A, d < 10 := by
    intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact hA.1 d hd
    · exact comp_bounded A d hd
  refine ⟨hb, ?_⟩
  have hh : (pairs (A ++ comp A)).head? = some 10 := by
    rw [realization_pairword n A hA]
    rfl
  generalize hd : A ++ comp A = D at *
  intro hz
  have hr : D.reverse.head? = some 0 := by rw [List.head?_reverse, hz]
  obtain ⟨tail, ht⟩ := List.head?_eq_some_iff.mp hr
  cases D with
  | nil => simp [pairs] at hh
  | cons d ds =>
    have hb0 := hb d (by simp)
    unfold pairs at hh
    rw [ht] at hh
    simp only [List.zipWith_cons_cons, List.head?_cons, Option.some.injEq] at hh
    omega

theorem realization_factorization (n : Nat) (A : List Nat) (hA : Realizes n A) :
    val 10 (A ++ comp A) = (10 ^ (n + 5) - 1) * gaugeQuotient n A := by
  have hc := comp_value A hA.1
  rw [realization_length n A hA] at hc
  have hq : gaugeQuotient n A = val 10 (comp A) + 1 := by
    unfold gaugeQuotient
    omega
  have hh : 10 ^ (n+5) - 1 = val 10 A + val 10 (comp A) := by omega
  rw [val_append, realization_length n A hA, hq, hh, ← hc]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

theorem realization_first_sum (n : Nat) (A : List Nat) (hA : Realizes n A) :
    step 10 ((10 ^ (n+5) - 1) * gaugeQuotient n A) =
      step 10 (X07FiveReturn.seed n) := by
  rw [← realization_factorization n A hA, step_eq_val_pairs 10 (by decide),
    digits_val 10 (by decide) _ (realization_canonical n A hA),
    realization_pairword n A hA, X07FiveReturn.first_step]
  rfl

theorem reference_quotient (n : Nat) :
    gaugeQuotient n (reference n) = 9 * 10 ^ (n+4) - 52 := by
  have hA : Realizes n (reference n) := ⟨reference_bounded n, reference_signed n⟩
  have he := realization_factorization n (reference n) hA
  rw [reference_digits] at he
  change X07FiveReturn.seed n = _ at he
  rw [X07FiveReturn.seed_formula] at he
  have hp : 0 < 10 ^ (n+5) - 1 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 1 ≤ n+5)
    omega
  exact (Nat.eq_of_mul_eq_mul_left hp he).symm

theorem realization_orbit_after_one (n : Nat) (A : List Nat)
    (hA : Realizes n A) (t : Nat) :
    orbit 10 ((10 ^ (n+5)-1) * gaugeQuotient n A) (t+1) =
      orbit 10 (X07FiveReturn.seed n) (t+1) := by
  induction t with
  | zero => exact realization_first_sum n A hA
  | succ t ih => exact congrArg (step 10) ih

theorem realization_nonpal (n : Nat) (A : List Nat) (hA : Realizes n A) :
    ¬ IsPal 10 ((10 ^ (n+5)-1) * gaugeQuotient n A) := by
  intro hp
  have h9 : 9 ∈ evalTmpl (X07FiveReturn.row 0) [n] := by
    simp [evalTmpl, evalHalf, evalSegs, X07FiveReturn.row]
  have hword : pairs (digits 10 ((10 ^ (n+5)-1) * gaugeQuotient n A)) =
      evalTmpl (X07FiveReturn.row 0) [n] := by
    rw [← realization_factorization n A hA,
      digits_val 10 (by decide) _ (realization_canonical n A hA)]
    exact realization_pairword n A hA
  rw [← hword] at h9
  unfold pairs at h9
  unfold IsPal at hp
  rw [← hp, List.zipWith_self] at h9
  obtain ⟨d, _, he⟩ := List.mem_map.mp h9
  omega

theorem realization_five_additions (n : Nat) (A : List Nat) (hA : Realizes n A) :
    orbit 10 ((10 ^ (n+5)-1) * gaugeQuotient n A) 5 =
      (10 ^ (n+6)-1) * (11 * 10 ^ (n+4)) := by
  rw [show 5 = 4+1 by rfl, realization_orbit_after_one n A hA,
    X07FiveReturn.five_step_return, X07FiveReturn.endpoint_formula]

theorem realization_all_nonpal (n : Nat) (A : List Nat) (hA : Realizes n A)
    (t : Nat) (ht : t ≤ 5) :
    ¬ IsPal 10 (orbit 10 ((10 ^ (n+5)-1) * gaugeQuotient n A) t) := by
  cases t with
  | zero => exact realization_nonpal n A hA
  | succ t =>
    rw [realization_orbit_after_one n A hA]
    exact X07FiveReturn.all_bridge_states_nonpal n (t+1) ht

end X07FiveReturnFullGauge

#print axioms X07FiveReturnFullGauge.reference_signed
#print axioms X07FiveReturnFullGauge.realization_first_sum
#print axioms X07FiveReturnFullGauge.realization_orbit_after_one
#print axioms X07FiveReturnFullGauge.realization_five_additions
#print axioms X07FiveReturnFullGauge.realization_all_nonpal
