import P196.DeletionRank

/-! Finite-horizon analogue of the existing bidirectional deletion-rank lemma.
The same two edge obligations are retained. A rank-zero conclusion is obtained
only when the point has enough actual path on BOTH sides; no periodicity or
unbounded physical margin is assumed. -/
namespace P196.DeletionRank

set_option autoImplicit false
set_option Elab.async false

/-- At an interior point, a positive deletion rank cannot be sustained when
the available actual path on each side is at least that point's own rank. -/
theorem rank_zero_of_finite_bidirectional_decrease
    (T : Nat) (rank : Nat → Nat) (removedOut : Nat → Bool)
    (edges : ∀ t, t < T →
      (0 < rank t → removedOut t = true →
        0 < rank (t+1) ∧ rank (t+1) < rank t) ∧
      (0 < rank (t+1) → removedOut (t+1) = false →
        0 < rank t ∧ rank t < rank (t+1)))
    (t : Nat) (left : rank t ≤ t) (right : t + rank t ≤ T) :
    rank t = 0 := by
  have hz : ∀ n : Nat, ∀ t : Nat, rank t = n → n ≤ t → t+n ≤ T → n = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t ht hl hr
      by_cases hn : n = 0
      · exact hn
      have hp : 0 < rank t := by omega
      cases ho : removedOut t with
      | true =>
        have hnext := (edges t (by omega)).1 hp ho
        have hnzero := ih (rank (t+1)) (by omega) (t+1) rfl (by omega) (by omega)
        omega
      | false =>
        have htpos : 0 < t := by omega
        have hpred : t-1+1 = t := by omega
        have hprev := (edges (t-1) (by omega)).2
        rw [hpred] at hprev
        have hback := hprev hp ho
        have hpzero := ih (rank (t-1)) (by omega) (t-1) rfl (by omega) (by omega)
        omega
  exact hz (rank t) t rfl left right

/-- A global upper rank bound gives a uniform two-sided interior margin. -/
theorem rank_zero_in_finite_interior
    (T bound : Nat) (rank : Nat → Nat) (removedOut : Nat → Bool)
    (edges : ∀ t, t < T →
      (0 < rank t → removedOut t = true →
        0 < rank (t+1) ∧ rank (t+1) < rank t) ∧
      (0 < rank (t+1) → removedOut (t+1) = false →
        0 < rank t ∧ rank t < rank (t+1)))
    (bounded : ∀ t, t ≤ T → rank t ≤ bound)
    (t : Nat) (left : bound ≤ t) (right : t+bound ≤ T) :
    rank t = 0 := by
  have ht : t ≤ T := by omega
  have hb := bounded t ht
  exact rank_zero_of_finite_bidirectional_decrease T rank removedOut edges t
    (by omega) (by omega)

#print axioms rank_zero_of_finite_bidirectional_decrease
#print axioms rank_zero_in_finite_interior
end P196.DeletionRank
