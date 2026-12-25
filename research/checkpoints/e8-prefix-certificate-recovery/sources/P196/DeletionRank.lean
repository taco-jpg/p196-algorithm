import Std

/-! Generic extraction of the positive-rank argument from
P196.U5Interface.ThirdColumn.three_columns_core.
No U5 table, physical interface, or finite phase count is imported.
Finite consumers must separately prove their concrete lookup obligations. -/
namespace P196.DeletionRank
universe u
set_option autoImplicit false
set_option Elab.async false

/-- A positive deletion rank must strictly decrease in its chosen direction.
A right inverse for next is enough; neither finiteness nor prev(next t)=t is
assumed. This applies to the rank along an actual path, not merely to an
unrealized edge relation. -/
theorem rank_zero_of_bidirectional_decrease {T : Type u}
    (next prev : T → T) (next_prev : ∀ t, next (prev t)=t)
    (rank : T → Nat) (removedOut : T → Bool)
    (edges : ∀ t,
      (0<rank t → removedOut t=true →
        0<rank (next t) ∧ rank (next t)<rank t) ∧
      (0<rank (next t) → removedOut (next t)=false →
        0<rank t ∧ rank t<rank (next t))) :
    ∀ t, rank t=0 := by
  have hz : ∀ n : Nat, ∀ t : T, rank t=n → n=0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t ht
      by_cases hn : n=0
      · exact hn
      have hp : 0<rank t := by omega
      cases ho : removedOut t with
      | true =>
        have hnext := (edges t).1 hp ho
        have hnzero := ih (rank (next t)) (by omega) (next t) rfl
        omega
      | false =>
        have hprev := (edges (prev t)).2
        rw [next_prev t] at hprev
        have hback := hprev hp ho
        have hpzero := ih (rank (prev t)) (by omega) (prev t) rfl
        omega
  intro t
  exact hz (rank t) t rfl

#print axioms rank_zero_of_bidirectional_decrease
end P196.DeletionRank
