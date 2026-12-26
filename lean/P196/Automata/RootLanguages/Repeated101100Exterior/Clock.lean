import P196.Automata.RootLanguages.Repeated101100.Main
import P196.Automata.RootLanguages.AdjacentCounts.Trace

/-! The literal repeated root word at every temporal phase. -/
namespace P196.PaperRepeated101100Exterior

open PaperRepeated101100

def clock (phase t : Nat) : Bool := G.getD ((phase+t)%6) false
def rootCoefficient (b r : Nat) : Nat := (coefficients b).getD (r%6) 0

theorem schedule_getD (k t : Nat) (ht : t < 6*k) :
    (schedule k).getD t false=clock 0 t := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    by_cases hs : t < 6
    · simp only [schedule,List.getD,List.getElem?_append]
      rw [if_pos (show t < G.length from hs)]
      simp [clock,Nat.mod_eq_of_lt hs]
    · have he : t=G.length+(t-6) := by change t=6+(t-6); omega
      change (G++schedule k).getD t false=clock 0 t
      rw [he,PaperAdjacentCounts.getD_append_right]
      rw [ih (t-6) (by omega)]
      unfold clock
      congr 1
      change (0+(t-6))%6=(0+(6+(t-6)))%6
      omega

theorem rotate_getD {α : Type} (xs : List α) (d : α) (n t : Nat)
    (hn : n ≤ xs.length) (ht : t < xs.length) :
    (rotate xs n).getD t d=xs.getD ((n+t)%xs.length) d := by
  simp only [rotate,List.getD,List.getElem?_append,List.length_drop]
  by_cases hs : t < xs.length-n
  · rw [if_pos hs,List.getElem?_drop,Nat.mod_eq_of_lt (show n+t < xs.length by omega)]
  · rw [if_neg hs,List.getElem?_take_of_lt (show t-(xs.length-n) < n by omega)]
    have hj : t-(xs.length-n) < xs.length := by omega
    have he : (n+t)%xs.length=t-(xs.length-n) := by
      rw [show n+t=xs.length+(t-(xs.length-n)) by omega]
      simp [Nat.add_mod,Nat.mod_eq_of_lt hj]
    rw [he]

theorem clock_schedule (k phase t : Nat) (hk : 0 < k) (ht : t < 6*k) :
    (rotatedSchedule k phase).getD t false=clock phase t := by
  unfold rotatedSchedule
  rw [rotate_getD _ _ _ _ (phase_bound k phase hk) (by rwa [schedule_length])]
  rw [schedule_length,schedule_getD _ _ (Nat.mod_lt _ (Nat.mul_pos (by decide) hk))]
  unfold clock
  simp only [Nat.zero_add]
  have hd : 6 ∣ 6*k := ⟨k,rfl⟩
  rw [Nat.mod_mod_of_dvd _ hd,Nat.add_mod,Nat.mod_mod_of_dvd _ hd,← Nat.add_mod]

theorem clock_six (phase t : Nat) : clock phase (t+6)=clock phase t := by
  unfold clock
  congr 1
  omega

theorem coefficient_six (b r : Nat) : rootCoefficient b (r+6)=rootCoefficient b r := by
  unfold rootCoefficient
  congr 1
  omega

end P196.PaperRepeated101100Exterior
