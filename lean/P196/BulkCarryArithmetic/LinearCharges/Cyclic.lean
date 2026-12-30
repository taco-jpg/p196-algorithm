import P196.BulkCarryArithmetic.LinearCharges.Congruence

/-! Exact cyclic reindexing for weighted sums. -/

namespace PaperBulkLinearCharges

open MovingCorridorFlux PaperAffineRuns

def next (m i : Nat) : Nat := (i + 1) % m
def prev (m i : Nat) : Nat := (i + m - 1) % m

theorem next_lt (m i : Nat) (hm : 0 < m) : next m i < m := Nat.mod_lt _ hm
theorem prev_lt (m i : Nat) (hm : 0 < m) : prev m i < m := Nat.mod_lt _ hm

theorem next_eq_of_lt (m i : Nat) (hi : i + 1 < m) : next m i = i + 1 :=
  Nat.mod_eq_of_lt hi

theorem next_last (m : Nat) (hm : 0 < m) : next m (m - 1) = 0 := by
  simp only [next, Nat.sub_add_cancel hm, Nat.mod_self]

theorem prev_zero (m : Nat) (hm : 0 < m) : prev m 0 = m - 1 := by
  simp only [prev, Nat.zero_add]
  exact Nat.mod_eq_of_lt (by omega)

theorem prev_eq_of_pos (m i : Nat) (hi : 0 < i) (him : i < m) : prev m i = i - 1 := by
  unfold prev
  rw [show i + m - 1 = (i - 1) + m by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt (by omega)

theorem prev_next (m i : Nat) (hm : 0 < m) (hi : i < m) : prev m (next m i) = i := by
  by_cases hn : i + 1 < m
  · rw [next_eq_of_lt m i hn, prev_eq_of_pos m (i + 1) (by omega) hn]
    omega
  · have he : i = m - 1 := by omega
    rw [he, next_last m hm, prev_zero m hm]

theorem next_prev (m i : Nat) (hm : 0 < m) (hi : i < m) : next m (prev m i) = i := by
  by_cases hz : i = 0
  · rw [hz, prev_zero m hm, next_last m hm]
  · rw [prev_eq_of_pos m i (by omega) hi]
    unfold next
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i), Nat.mod_eq_of_lt hi]

theorem sum_next (f : Nat → Int) (m : Nat) (hm : 0 < m) :
    prefixSum (fun i => f (next m i)) m = prefixSum f m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [prefixSum]
  have he : prefixSum (fun i => f (next (n + 1) i)) n =
      prefixSum (fun i => f (i + 1)) n := by
    apply sum_congr
    intro i hi
    congr 1
    exact Nat.mod_eq_of_lt (by omega)
  rw [he, prefixSum_shift]
  have hn : next (n + 1) n = 0 := by simp [next]
  rw [hn]
  simp only [window, prefixSum]
  omega

theorem sum_prev (f : Nat → Int) (m : Nat) (hm : 0 < m) :
    prefixSum (fun i => f (prev m i)) m = prefixSum f m := by
  have he := sum_next (fun i => f (prev m i)) m hm
  have hh : prefixSum (fun i => f (prev m (next m i))) m = prefixSum f m := by
    apply sum_congr
    intro i hi
    rw [prev_next m i hm hi]
  rw [hh] at he
  exact he.symm

theorem dot_next (m : Nat) (hm : 0 < m) (q a : Nat → Int) :
    dot m q (fun i => a (next m i)) = dot m (fun i => q (prev m i)) a := by
  have he := sum_next (fun i => q (prev m i) * a i) m hm
  have hh : prefixSum (fun i => q (prev m (next m i)) * a (next m i)) m =
      dot m q (fun i => a (next m i)) := by
    apply sum_congr
    intro i hi
    rw [prev_next m i hm hi]
  rw [hh] at he
  exact he

theorem dot_prev (m : Nat) (hm : 0 < m) (q a : Nat → Int) :
    dot m q (fun i => a (prev m i)) = dot m (fun i => q (next m i)) a := by
  have he := sum_prev (fun i => q (next m i) * a i) m hm
  have hh : prefixSum (fun i => q (next m (prev m i)) * a (prev m i)) m =
      dot m q (fun i => a (prev m i)) := by
    apply sum_congr
    intro i hi
    rw [next_prev m i hm hi]
  rw [hh] at he
  exact he

end PaperBulkLinearCharges
