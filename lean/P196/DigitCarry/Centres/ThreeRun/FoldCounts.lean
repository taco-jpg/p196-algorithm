import P196.DigitCarry.Centres.ThreeRun.Folds
import P196.DigitCarry.Centres.ThreeRun.Count

/-! Exact maximal-run counts, including all empty-tail boundary cases. -/

namespace PaperThreeRun

theorem count_lowHigh_one (a B U : Nat) (hU : 0<U) :
    runCount (lowHighFoldOne a B U)=5 := by
  cases U with
  | zero => omega
  | succ U =>
    simp [lowHighFoldOne,List.append_assoc,runCount_replicate_append,runCount_cons,
      runCount_replicate,runCount,List.head?_append,List.head?_replicate]
    all_goals (repeat' (first | omega | split))

theorem count_lowHigh (a B U V : Nat) :
    runCount (lowHighFold a B U V) =
      1 + (if U=0 then 0 else 2) + (if a=B then 0 else 2) + (if V=0 then 0 else 2) := by
  cases U <;> cases V <;>
    simp [lowHighFold,List.append_assoc,runCount_replicate_append,runCount_cons,
      runCount_replicate,runCount,List.head?_append,List.head?_replicate]
  all_goals (repeat' (first | omega | split))

theorem count_neutralHigh (B U V : Nat) (hB : 1≤B) (hB9 : B≤9) :
    runCount (neutralHighFold B U V) =
      3 + (if U=0 then 0 else 2) + (if V=0 then 0 else 2) := by
  cases U <;> cases V <;>
    simp [neutralHighFold,List.append_assoc,runCount_replicate_append,runCount_cons,
      runCount_replicate,runCount,List.head?_append,List.head?_replicate]
  all_goals (repeat' (first | omega | split))

theorem count_high (A B U V : Nat) (hA : 0<A) :
    runCount (highFold A B U V) =
      if A=B then 3 else
        1 + (if U=0 then (if B=0 then 0 else 2) else 4) + (if V=0 then 0 else 2) := by
  cases U <;> cases V <;>
    simp [highFold,List.append_assoc,runCount_replicate_append,runCount_cons,
      runCount_replicate,runCount,List.head?_append,List.head?_replicate]
  all_goals (repeat' (first | omega | split))

theorem lowHigh_survivor_iff (a B U V : Nat) (hwidth : 5≤2*(U+1)+(V+2)) :
    runCount (lowHighFold a B U V)≤3 ↔ a=B ∧ (U=0 ∨ V=0) := by
  rw [count_lowHigh]
  all_goals (repeat' (first | omega | split))

theorem neutralHigh_escape (B U V : Nat) (hB : 1≤B) (hB9 : B≤9)
    (hwidth : 5≤2*(U+1)+(V+1)) : 5≤runCount (neutralHighFold B U V) := by
  rw [count_neutralHigh B U V hB hB9]
  all_goals (repeat' (first | omega | split))

theorem high_survivor_iff (A B U V : Nat) (hA : 0<A)
    (hwidth : 5≤2*(U+1)+(V+1)) :
    runCount (highFold A B U V)≤3 ↔ A=B ∨ (U=0 ∧ B=0) := by
  rw [count_high A B U V hA]
  all_goals (repeat' (first | omega | split))

theorem lowHigh_distinct_escape (a B U V : Nat) (hab : a≠B)
    (hwidth : 5≤2*(U+1)+(V+2)) : 5≤runCount (lowHighFold a B U V) := by
  rw [count_lowHigh]
  all_goals (repeat' (first | omega | split))

theorem high_distinct_escape (A B U V : Nat) (hA : 0<A) (hab : A≠B)
    (hn : 0<U ∨ 0<B) (hwidth : 5≤2*(U+1)+(V+1)) :
    5≤runCount (highFold A B U V) := by
  rw [count_high A B U V hA]
  all_goals (repeat' (first | omega | split))

theorem lowHigh_count_gap (a B U V : Nat) :
    runCount (lowHighFold a B U V)≤3 ∨ 5≤runCount (lowHighFold a B U V) := by
  rw [count_lowHigh]
  all_goals (repeat' (first | omega | split))

theorem high_count_gap (A B U V : Nat) (hA : 0<A) :
    runCount (highFold A B U V)≤3 ∨ 5≤runCount (highFold A B U V) := by
  rw [count_high A B U V hA]
  all_goals (repeat' (first | omega | split))

theorem replicate_five_merge (a U V : Nat) :
    List.replicate U a ++ [a] ++ List.replicate V a ++ [a] ++ List.replicate U a =
      List.replicate (2*U+V+2) a := by
  change List.replicate U a ++ List.replicate 1 a ++ List.replicate V a ++
    List.replicate 1 a ++ List.replicate U a = _
  simp only [List.replicate_append_replicate]
  congr 1
  omega

theorem high_equal_shape (A U V : Nat) :
    highFold A A U V = three A (2*A) 1 (2*U+V+2) := by
  have hm := replicate_five_merge (2*A) U V
  have ha : A+A=2*A := by omega
  simp only [highFold,ha,three,List.replicate_one]
  simpa only [List.append_assoc] using congrArg (fun xs : List Nat => [A]++xs++[A]) hm

theorem high_zero_shape (A V : Nat) : highFold A 0 0 V=three A 0 2 V := by
  simp [highFold,three,List.replicate_succ,List.append_assoc]

theorem lowHigh_IIA_shape (a V : Nat) :
    lowHighFold a a 0 V=three (2*a+1) (2*a+2) 2 V := by
  simp [lowHighFold,three,List.replicate_succ,List.append_assoc]

theorem lowHigh_IIB_shape (a U : Nat) :
    lowHighFold a a U 0=three (2*a) (2*a+1) U 4 := by
  simp [lowHighFold,three,List.replicate_succ,List.append_assoc]

end PaperThreeRun
