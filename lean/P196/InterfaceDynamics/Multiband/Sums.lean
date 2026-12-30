import P196.InterfaceDynamics.Multiband.Ordinary

/-! Exact raw-block sums, before any reduction modulo9. Outgoing carry mass
is computed by the same normalizer used in the complete ordinary bridge. -/

namespace PaperMultiBand

open Agent109

theorem entrance_balance (s e : Nat) : entrance s e + 10 * kOf s = s + e := by
  unfold entrance kOf
  split <;> omega

theorem stable_balance (s : Nat) : tOf s + 9 * kOf s = s := by
  unfold tOf kOf
  split <;> omega

theorem phase_balance (s : Nat) : phase s + 18 * kOf s = 2 * s := by
  have h := stable_balance s
  unfold phase
  omega

theorem zipAdd_sum (A B : Word) (h : A.length = B.length) :
    (zipAdd A B).sum = A.sum + B.sum := by
  rw [zipAdd_eq_zipWith]
  exact Agent2Exterior.sum_zipWith_add A B h

theorem pair_sum (W : Word) : (pair W).sum = 2 * W.sum := by
  rw [pair, zipAdd_sum _ _ (by simp), Agent2Exterior.sum_reverse]
  omega

theorem rawInterior_sum (a b : Nat) (A : Word) (g : Nat) (hg : g ≤ 1) :
    (rawInterior a b A g).sum +
        9 * ((2 - g) * (kOf a + kOf b) + carryMass A (kOf a) + carryMass A.reverse (kOf b)) =
      2 * A.sum + (2 - g) * (a + b) := by
  have hD := norm_sum_exact A (kOf a)
  have hE := norm_sum_exact A.reverse (kOf b)
  rw [Agent2Exterior.sum_reverse] at hE
  have hta := stable_balance a
  have htb := stable_balance b
  have hva := entrance_balance a (norm A.reverse (kOf b)).2
  have hvb := entrance_balance b (norm A (kOf a)).2
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
  · simp only [rawInterior, if_pos rfl, ite_true]
    rw [zipAdd_sum _ _ (by simp [norm_length])]
    simp only [Agent2Exterior.sum_append, Agent2Exterior.sum_reverse, List.sum_cons,
      List.sum_nil, Nat.add_zero, Nat.sub_zero]
    omega
  · simp only [rawInterior, Nat.one_ne_zero, if_false]
    rw [zipAdd_sum _ _ (by simp [norm_length])]
    simp only [Agent2Exterior.sum_append, Agent2Exterior.sum_reverse, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    omega

theorem rawCenter_sum (a : Nat) (C : Word) (g : Nat) (hg : g ≤ 1) :
    (rawCenter a C g).sum + 9 * ((4 - 2 * g) * kOf a + 2 * carryMass C (kOf a)) =
      2 * C.sum + (4 - 2 * g) * a := by
  have hD := norm_sum_exact C (kOf a)
  have ht := stable_balance a
  have hv := entrance_balance a (norm C (kOf a)).2
  rw [rawCenter, pair_sum]
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
  all_goals simp only [coreDigits, if_pos rfl, ite_true, Nat.one_ne_zero, if_false,
    Agent2Exterior.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
  all_goals omega

theorem rawExterior_sum (s : Nat) (B : Word) (g : Nat)
    (hg : g ≤ 1) (hcarry : (norm B.reverse (kOf s)).2 = g) :
    (rawExterior s B g).sum + 9 * (carryMass B 0 + carryMass B.reverse (kOf s)) =
      2 * B.sum + (2 - g) * tOf s := by
  have hD := norm_sum_exact B 0
  have hE := norm_sum_exact B.reverse (kOf s)
  rw [Agent2Exterior.sum_reverse, hcarry] at hE
  have ht := stable_balance s
  have hv := entrance_balance s (norm B 0).2
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
  · simp only [rawExterior, if_pos rfl, ite_true]
    rw [zipAdd_sum _ _ (by simp [norm_length])]
    simp only [Agent2Exterior.sum_append, Agent2Exterior.sum_reverse, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    omega
  · simp only [rawExterior, Nat.one_ne_zero, if_false]
    rw [zipAdd_sum _ _ (by simp [norm_length])]
    simp only [Agent2Exterior.sum_append, Agent2Exterior.sum_reverse, List.sum_cons,
      List.sum_nil, Nat.add_zero]
    omega

end PaperMultiBand

#print axioms PaperMultiBand.rawInterior_sum
#print axioms PaperMultiBand.rawCenter_sum
#print axioms PaperMultiBand.rawExterior_sum
