import P196.Boundaries.Seam76.MovingCutPorts.WindowProjection

namespace N76MovingCutPorts

/-- The full odd moving window emits one extra fixed-border coefficient at the
right. The immediately following (even, stationary) window tests this value
using the actual normalization carries of its whole source.  The source and
target are nonempty as witnessed by their list forms.  The two equalities
are local raw-list splice equations, not independent guessed carry streams. -/
theorem odd_two_window_projection (i : Fin 6) (Q A : List Nat)
    (y lowIn highIn nextLowIn p q H : Nat) (pre : List Nat)
    (hQ : ∀ x ∈ Q, x ≤ 18) (hA : ∀ x ∈ A, x ≤ 18)
    (hl : lowIn ≤ 1) (hnl : nextLowIn ≤ 1)
    (hadded : p + q = (oddCuts i).newTail (norm Q lowIn).2)
    (hfirst : List.zipWith (·+·) ((norm Q lowIn).1 ++ [p])
      ((norm Q.reverse highIn).1.reverse ++ [q]) = pre ++ (A ++ [y]))
    (hsecond : (List.zipWith (·+·)
      ((norm (A ++ [y]) nextLowIn).1 ++
        [if (norm (A ++ [y]) nextLowIn).2 = 0 then (oddCuts i).nextLowHead0
          else (oddCuts i).nextLowHead1])
      (H :: (norm (A ++ [y]).reverse (oddCuts i).nextHighIn).1.reverse)).getLast? =
        some (oddCuts i).nextTarget) :
    (norm Q lowIn).2 = 0 ∧ y = (oddCuts i).forcedTail ∧
      (norm (A ++ [y]) nextLowIn).2 = (oddCuts i).forcedNextExit := by
  let e := (norm Q lowIn).2
  let c := (norm A nextLowIn).2
  have he : e ≤ 1 := norm_exit_bound _ _ hQ hl
  have hc : c ≤ 1 := norm_exit_bound _ _ hA hnl
  have hlen : (norm Q lowIn).1.length = (norm Q.reverse highIn).1.reverse.length := by
    simp [norm_length]
  rw [List.zipWith_append hlen] at hfirst
  have hy := congrArg List.getLast? hfirst
  simp [List.getLast?_append] at hy
  have hy' : y = (oddCuts i).newTail e := by
    change p + q = (oddCuts i).newTail e at hadded
    omega
  have hlow : norm (A ++ [y]) nextLowIn =
      ((norm A nextLowIn).1 ++ [digit y c], carry y c) := by
    rw [norm_append]
    simp [norm,c]
  have hhigh : (norm (A ++ [y]).reverse (oddCuts i).nextHighIn).1.reverse =
      (norm A.reverse (carry y (oddCuts i).nextHighIn)).1.reverse ++
        [digit y (oddCuts i).nextHighIn] := by
    simp [List.reverse_append, norm]
  rw [hlow,hhigh] at hsecond
  simp only [Prod.fst,Prod.snd,← List.append_assoc, ← List.cons_append] at hsecond
  -- Regroup around the common final column, preserving its actual digits.
  have hlen2 : ((norm A nextLowIn).1 ++ [digit y c]).length =
      (H :: (norm A.reverse (carry y (oddCuts i).nextHighIn)).1.reverse).length := by
    simp [norm_length, Nat.add_comm]
  have hsecond' : (List.zipWith (·+·)
      (((norm A nextLowIn).1 ++ [digit y c]) ++
        [if carry y c = 0 then (oddCuts i).nextLowHead0 else (oddCuts i).nextLowHead1])
      ((H :: (norm A.reverse (carry y (oddCuts i).nextHighIn)).1.reverse) ++
        [digit y (oddCuts i).nextHighIn])).getLast? = some (oddCuts i).nextTarget := by
    simpa only [List.append_assoc,List.cons_append] using hsecond
  rw [List.zipWith_append hlen2] at hsecond'
  simp [List.getLast?_append] at hsecond'
  have hok : (oddCuts i).nextRightOK e c := by
    unfold OddCut.nextRightOK
    rw [← hy']
    omega
  have h := (odd_cut_two_phase_exact i ⟨e, by omega⟩ ⟨c, by omega⟩).mp hok
  rw [hlow]
  simpa only [Prod.snd,hy'] using h

#print axioms odd_two_window_projection
end N76MovingCutPorts
