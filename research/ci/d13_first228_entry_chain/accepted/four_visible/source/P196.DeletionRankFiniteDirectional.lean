import P196.DeletionRankFinite

/-! Direction-sensitive finite-horizon deletion ranks.
The positive descent direction is preserved along its chosen step. Therefore
left-directed ranks require only a left margin and right-directed ranks require
only a right margin. Every use remains inside the actual finite path. -/
namespace P196.DeletionRank

set_option autoImplicit false
set_option Elab.async false

/-- A positive rank cannot survive with enough actual path in its OWN chosen
direction. The explicit inside premise rules out references beyond the path. -/
theorem rank_zero_of_directional_finite_decrease
    (T : Nat) (rank : Nat → Nat) (removedOut : Nat → Bool)
    (edges : ∀ t, t < T →
      (0 < rank t → removedOut t = true →
        0 < rank (t+1) ∧ rank (t+1) < rank t) ∧
      (0 < rank (t+1) → removedOut (t+1) = false →
        0 < rank t ∧ rank t < rank (t+1)))
    (t : Nat) (inside : t ≤ T)
    (left : removedOut t = false → rank t ≤ t)
    (right : removedOut t = true → t + rank t ≤ T) :
    rank t = 0 := by
  have hz : ∀ n : Nat, ∀ t : Nat, rank t = n → t ≤ T →
      (removedOut t = false → n ≤ t) →
      (removedOut t = true → t+n ≤ T) → n = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro t ht hins hl hr
      by_cases hn : n = 0
      · exact hn
      have hp : 0 < rank t := by omega
      cases ho : removedOut t with
      | true =>
        have hmargin := hr ho
        have hedge := edges t (by omega)
        have hnext := hedge.1 hp ho
        have hdir : removedOut (t+1) = true := by
          cases hdir : removedOut (t+1) with
          | true => rfl
          | false =>
            have hback := hedge.2 hnext.1 hdir
            omega
        have hnzero := ih (rank (t+1)) (by omega) (t+1) rfl (by omega)
          (by intro h; rw [hdir] at h; cases h)
          (by intro _; omega)
        omega
      | false =>
        have hmargin := hl ho
        have htpos : 0 < t := by omega
        have hpred : t-1+1 = t := by omega
        have hedge := edges (t-1) (by omega)
        rw [hpred] at hedge
        have hprev := hedge.2 hp ho
        have hdir : removedOut (t-1) = false := by
          cases hdir : removedOut (t-1) with
          | false => rfl
          | true =>
            have hforward := hedge.1 hprev.1 hdir
            omega
        have hpzero := ih (rank (t-1)) (by omega) (t-1) rfl (by omega)
          (by intro _; omega)
          (by intro h; rw [hdir] at h; cases h)
        omega
  exact hz (rank t) t rfl inside left right

/-- Separate upper bounds for the two deletion directions give asymmetric
finite margins. No closed walk or periodic continuation is assumed. -/
theorem rank_zero_in_asymmetric_finite_interior
    (T leftBound rightBound : Nat) (rank : Nat → Nat) (removedOut : Nat → Bool)
    (edges : ∀ t, t < T →
      (0 < rank t → removedOut t = true →
        0 < rank (t+1) ∧ rank (t+1) < rank t) ∧
      (0 < rank (t+1) → removedOut (t+1) = false →
        0 < rank t ∧ rank t < rank (t+1)))
    (boundedLeft : ∀ t, t ≤ T → removedOut t = false → rank t ≤ leftBound)
    (boundedRight : ∀ t, t ≤ T → removedOut t = true → rank t ≤ rightBound)
    (t : Nat) (left : leftBound ≤ t) (right : t+rightBound ≤ T) :
    rank t = 0 := by
  have ht : t ≤ T := by omega
  apply rank_zero_of_directional_finite_decrease T rank removedOut edges t ht
  · intro ho
    have hb := boundedLeft t ht ho
    omega
  · intro ho
    have hb := boundedRight t ht ho
    omega

#print axioms rank_zero_of_directional_finite_decrease
#print axioms rank_zero_in_asymmetric_finite_interior
end P196.DeletionRank
