import P196.Dynamics.RepunitQuotients.PalindromicSources.Signed
import P196.Dynamics.RepunitQuotients.PalindromicSources.Dynamics

/-! The same signed differences give the same actual first sum for every
bounded decimal realization, not only the chosen residue-adjusted representative. -/

namespace PaperX07PalindromicSources

open Agent120.Neutral MultiCounterJunction LatticeBand PaperX07Renewal

theorem realization_length (counts A : List Nat) (hpal : counts.reverse = counts)
    (hd : signedDifferences A = signedWord counts) : A.length = width counts := by
  have he := congrArg List.length (hd.trans (source_signed_differences counts hpal).symm)
  simpa only [signed_differences_length, sourceA_length] using he

theorem realization_pairword (counts A : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) (ha : ∀ a ∈ A, a < 10)
    (hd : signedDifferences A = signedWord counts) :
    pairs (A ++ comp A) = word (row 0) (countBlocks counts) := by
  rw [same_differences_pairword A (sourceA counts) ha (sourceA_bounded counts)
    (hd.trans (source_signed_differences counts hpal).symm)]
  change pairs (sourceDigits counts) = _
  rw [← source_actual_digits]
  exact source_pairword counts hne hpal

theorem canonical_of_pair_head (D : List Nat) (hd : ∀ d ∈ D, d < 10)
    (hh : (pairs D).head? = some 16) : Canonical 10 D := by
  refine ⟨hd, ?_⟩
  intro hz
  have hr : D.reverse.head? = some 0 := by rw [List.head?_reverse, hz]
  obtain ⟨tail, ht⟩ := List.head?_eq_some_iff.mp hr
  cases D with
  | nil => simp [pairs] at hh
  | cons d ds =>
    have hb := hd d (by simp)
    unfold pairs at hh
    rw [ht] at hh
    simp only [List.zipWith_cons_cons, List.head?_cons, Option.some.injEq] at hh
    omega

theorem realization_canonical (counts A : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) (ha : ∀ a ∈ A, a < 10)
    (hd : signedDifferences A = signedWord counts) : Canonical 10 (A ++ comp A) := by
  apply canonical_of_pair_head
  · intro d h
    rcases List.mem_append.mp h with h | h
    · exact ha d h
    · exact comp_bounded A d h
  · rw [realization_pairword counts A hne hpal ha hd]
    rfl

theorem realization_factorization (counts A : List Nat) (hpal : counts.reverse = counts)
    (ha : ∀ a ∈ A, a < 10) (hd : signedDifferences A = signedWord counts) :
    val 10 (A ++ comp A) = (10 ^ width counts - 1) * (10 ^ width counts - val 10 A) := by
  have hc := comp_value A ha
  rw [realization_length counts A hpal hd] at hc
  have hq : 10 ^ width counts - val 10 A = val 10 (comp A) + 1 := by omega
  have hh : 10 ^ width counts - 1 = val 10 A + val 10 (comp A) := by omega
  rw [val_append, realization_length counts A hpal hd, hq, hh, ← hc]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

/-- No first-sum identity is assumed: actual canonical decimal digits are
recovered from the bounded realization, and the coefficient word is then computed. -/
theorem realization_first_sum (counts A : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) (ha : ∀ a ∈ A, a < 10)
    (hd : signedDifferences A = signedWord counts) :
    step 10 ((10 ^ width counts - 1) * (10 ^ width counts - val 10 A)) = step 10 (source counts) := by
  rw [← realization_factorization counts A hpal ha hd, step_eq_val_pairs 10 (by decide),
    digits_val 10 (by decide) _ (realization_canonical counts A hne hpal ha hd),
    realization_pairword counts A hne hpal ha hd, source_first_sum counts hne hpal]

theorem realization_nonpal (counts A : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) (ha : ∀ a ∈ A, a < 10)
    (hd : signedDifferences A = signedWord counts) :
    ¬ IsPal 10 ((10 ^ width counts - 1) * (10 ^ width counts - val 10 A)) := by
  intro hp
  have h7 : 7 ∈ word (row 0) (countBlocks counts) := by simp [word, half, row]
  have hword : pairs (digits 10 ((10 ^ width counts - 1) * (10 ^ width counts - val 10 A))) =
      word (row 0) (countBlocks counts) := by
    rw [← realization_factorization counts A hpal ha hd,
      digits_val 10 (by decide) _ (realization_canonical counts A hne hpal ha hd)]
    exact realization_pairword counts A hne hpal ha hd
  rw [← hword] at h7
  unfold pairs at h7
  unfold IsPal at hp
  rw [← hp, List.zipWith_self] at h7
  obtain ⟨d, _, he⟩ := List.mem_map.mp h7
  omega

theorem realization_orbit_after_one (counts A : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) (ha : ∀ a ∈ A, a < 10)
    (hd : signedDifferences A = signedWord counts) (t : Nat) :
    orbit 10 ((10 ^ width counts - 1) * (10 ^ width counts - val 10 A)) (1 + t) =
      orbit 10 (source counts) (1 + t) := by
  rw [orbit_add, orbit_add]
  change orbit 10 (step 10 ((10 ^ width counts - 1) * (10 ^ width counts - val 10 A))) t =
    orbit 10 (step 10 (source counts)) t
  rw [realization_first_sum counts A hne hpal ha hd]

theorem realization_eleven_additions (counts A : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) (ha : ∀ a ∈ A, a < 10)
    (hd : signedDifferences A = signedWord counts) :
    orbit 10 ((10 ^ width counts - 1) * (10 ^ width counts - val 10 A)) 11 =
      17039 * (10 ^ (2 * width counts) - 1) := by
  rw [show 11 = 1 + 10 by rfl, realization_orbit_after_one counts A hne hpal ha hd]
  exact source_eleven_additions counts hne hpal

theorem realization_all_nonpal (counts A : List Nat) (hne : counts ≠ [])
    (hpal : counts.reverse = counts) (ha : ∀ a ∈ A, a < 10)
    (hd : signedDifferences A = signedWord counts) (t : Nat) (ht : t ≤ 11) :
    ¬ IsPal 10 (orbit 10 ((10 ^ width counts - 1) * (10 ^ width counts - val 10 A)) t) := by
  cases t with
  | zero => exact realization_nonpal counts A hne hpal ha hd
  | succ t =>
    rw [show t + 1 = 1 + t by omega, realization_orbit_after_one counts A hne hpal ha hd]
    exact source_all_nonpal counts hne hpal (1 + t) (by omega)

#print axioms realization_first_sum
#print axioms realization_eleven_additions
#print axioms realization_all_nonpal

end PaperX07PalindromicSources
