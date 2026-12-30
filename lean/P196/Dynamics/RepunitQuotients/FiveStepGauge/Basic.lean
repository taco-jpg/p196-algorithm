import P196.Dynamics.RepunitQuotients.FiveStepReturn.Basic
import P196.Dynamics.RepunitQuotients.Mod11.Basic

/-!
A different digit realization of the five-step return's pair word.
At odd widths its quotient is divisible by eleven, unlike the original source.
The complete orbit after the first addition is identical to the old source's
orbit. No infinite return cycle or scalar reachability assertion is supplied.
-/

namespace X07FiveReturnGauge

open Agent120.Neutral LatticeBand MultiCounterJunction

def lowHalf (n : Nat) : List Nat := [5,7,4] ++ List.replicate n 9 ++ [4,2,4]
def highHalf (n : Nat) : List Nat := [5,7,5] ++ List.replicate n 0 ++ [5,2,4]
def sourceDigits (n : Nat) : List Nat := lowHalf n ++ (highHalf n).reverse
def seed (n : Nat) : Nat := val 10 (sourceDigits n)

theorem source_canonical (n : Nat) : Canonical 10 (sourceDigits n) := by
  constructor
  · intro d hd
    simp [sourceDigits, lowHalf, highHalf, List.mem_append, List.mem_replicate] at hd
    omega
  · have ht : (sourceDigits n).getLast? = some 5 := by
      rw [sourceDigits, List.getLast?_append, List.getLast?_reverse]
      rfl
    rw [ht]
    decide

theorem half_length (n : Nat) : (lowHalf n).length = (highHalf n).length := by
  simp [lowHalf, highHalf]

theorem half_sums (n : Nat) :
    List.zipWith (· + ·) (lowHalf n) (highHalf n) =
      evalHalf (X07FiveReturn.row 0) [n+1] := by
  unfold lowHalf highHalf
  rw [List.zipWith_append (by simp : ([5,7,4] ++ List.replicate n 9).length =
      ([5,7,5] ++ List.replicate n 0).length)]
  rw [List.zipWith_append (by decide : ([5,7,4] : List Nat).length = [5,7,5].length)]
  simp [List.zipWith_replicate, evalHalf, evalSegs, X07FiveReturn.row,
    X07FiveReturn.rp_singleton, List.replicate_succ', List.append_assoc]
  calc
    List.replicate n 9 ++ [9,4,8] =
        (List.replicate n 9 ++ [9]) ++ [4,8] := by
          rw [List.append_assoc]
          rfl
    _ = List.replicate (n+1) 9 ++ [4,8] :=
      congrArg (fun ds : List Nat => ds ++ [4,8])
        (List.replicate_succ' (n := n) (a := 9)).symm
    _ = 9 :: (List.replicate n 9 ++ [4,8]) := by
      rw [List.replicate_succ, List.cons_append]

theorem source_pairs (n : Nat) :
    pairs (sourceDigits n) = evalTmpl (X07FiveReturn.row 0) [n+1] := by
  unfold sourceDigits pairs
  rw [List.reverse_append, List.reverse_reverse,
    List.zipWith_append (half_length n),
    zipWith_add_reverse_swap (lowHalf n) (highHalf n) (half_length n), half_sums]
  rfl

theorem first_step (n : Nat) : step 10 (seed n) = X07FiveReturn.phase 0 (n+1) := by
  rw [step_eq_val_pairs 10 (by decide)]
  unfold seed
  rw [digits_val 10 (by decide) _ (source_canonical n), source_pairs]
  rfl

theorem seed_nonpal (n : Nat) : ¬ IsPal 10 (seed n) := by
  unfold IsPal seed
  rw [digits_val 10 (by decide) _ (source_canonical n)]
  intro h
  have hh := congrArg (fun ds : List Nat => ds.take 3) h
  simp [sourceDigits, lowHalf, highHalf, List.reverse_append] at hh

/-- The changed source digits have no effect after the first ordinary addition. -/
theorem orbit_eq_after_first (n t : Nat) :
    orbit 10 (seed n) (t+1) = orbit 10 (X07FiveReturn.seed (n+1)) (t+1) := by
  induction t with
  | zero => simp only [orbit, first_step, X07FiveReturn.first_step]
  | succ t ih => exact congrArg (step 10) ih

theorem five_step_return (n : Nat) :
    orbit 10 (seed n) 5 = X07FiveReturn.phase 4 (n+1) := by
  rw [orbit_eq_after_first n 4]
  exact X07FiveReturn.five_step_return (n+1)

theorem all_bridge_states_nonpal (n t : Nat) (ht : t ≤ 5) :
    ¬ IsPal 10 (orbit 10 (seed n) t) := by
  cases t with
  | zero => exact seed_nonpal n
  | succ t =>
    rw [orbit_eq_after_first]
    exact X07FiveReturn.all_bridge_states_nonpal (n+1) (t+1) ht

theorem seed_formula (n : Nat) :
    seed n = (10^(n+6)-1) * (575*10^(n+3)+525) := by
  have hv := X07FiveReturn.value_nines n
  unfold seed sourceDigits lowHalf highHalf
  simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.append_assoc]
  simp [val_append, X07FiveReturn.value_zeros, Nat.pow_add]
  have hA : 10^n * 1000000 - 1 =
      val 10 (List.replicate n 9) * 1000000 + 999999 := by omega
  rw [hA, ← hv]
  simp only [Nat.mul_add, Nat.add_mul]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  omega

theorem return_arithmetic (n : Nat) :
    orbit 10 ((10^(n+6)-1) * (575*10^(n+3)+525)) 5 =
      (10^(n+7)-1) * (11*10^(n+5)) := by
  rw [← seed_formula, five_step_return, X07FiveReturn.endpoint_formula]

theorem return_all_h (h : Nat) (hh : 6 ≤ h) :
    orbit 10 ((10^h-1) * (575*10^(h-3)+525)) 5 =
      (10^(h+1)-1) * (11*10^(h-1)) := by
  have h0 : h-6+6 = h := by omega
  have h1 : h-6+3 = h-3 := by omega
  have h2 : h-6+7 = h+1 := by omega
  have h3 : h-6+5 = h-1 := by omega
  simpa only [h0, h1, h2, h3] using return_arithmetic (h-6)

theorem return_all_h_nonpal (h t : Nat) (hh : 6 ≤ h) (ht : t ≤ 5) :
    ¬ IsPal 10 (orbit 10 ((10^h-1) * (575*10^(h-3)+525)) t) := by
  have h0 : h-6+6 = h := by omega
  have h1 : h-6+3 = h-3 := by omega
  simpa only [seed_formula, h0, h1] using all_bridge_states_nonpal (h-6) t ht

theorem same_orbit_all_h (h t : Nat) (hh : 6 ≤ h) :
    orbit 10 ((10^h-1) * (575*10^(h-3)+525)) (t+1) =
      orbit 10 ((10^h-1) * (9*10^(h-1)-52)) (t+1) := by
  have h0 : h-6+6 = h := by omega
  have h1 : h-6+3 = h-3 := by omega
  have h2 : h-6+1+5 = h := by omega
  have h3 : h-6+1+4 = h-1 := by omega
  simpa only [seed_formula, X07FiveReturn.seed_formula, h0, h1, h2, h3] using
    orbit_eq_after_first (h-6) t

theorem source_mod11 (h : Nat) (hh : 6 ≤ h) :
    (575*10^(h-3)+525) % 11 = if h % 2 = 0 then 5 else 0 := by
  have hp := X07QuotientMod11.ten_pow_mod11 (h-3)
  by_cases he : h % 2 = 0
  · have he' : (h-3) % 2 ≠ 0 := by omega
    simp only [if_neg he'] at hp
    simp only [if_pos he]
    omega
  · have he' : (h-3) % 2 = 0 := by omega
    simp only [if_pos he'] at hp
    simp only [if_neg he]
    omega

theorem source_mod9 (h : Nat) : (575*10^(h-3)+525) % 9 = 2 := by
  have hp := congrArg (fun x => x % 9) (AstraModular.ten_pow_mod99 (h-3))
  simp only [Nat.mod_mod_of_dvd _ (by decide : 9 ∣ 99)] at hp
  split at hp <;> omega

theorem source_guard (h : Nat) (hh : 6 ≤ h) :
    0 < 575*10^(h-3)+525 ∧ 575*10^(h-3)+525 < 10^h ∧
      (575*10^(h-3)+525) % 9 = 2 := by
  have hp : 1000 ≤ 10^(h-3) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 10) (show 3 ≤ h-3 by omega)
  have he : 10^h = 10^(h-3)*1000 := by
    have hh' : h-3+3 = h := by omega
    rw [← hh', Nat.pow_add]
    rfl
  exact ⟨by omega, by omega, source_mod9 h⟩

theorem odd_width_source_dvd11 (h : Nat) (hh : 6 ≤ h) (ho : h % 2 ≠ 0) :
    11 ∣ 575*10^(h-3)+525 := by
  apply Nat.dvd_of_mod_eq_zero
  simpa only [if_neg ho] using source_mod11 h hh

end X07FiveReturnGauge

#print axioms X07FiveReturnGauge.return_all_h
#print axioms X07FiveReturnGauge.return_all_h_nonpal
#print axioms X07FiveReturnGauge.same_orbit_all_h
#print axioms X07FiveReturnGauge.source_guard
#print axioms X07FiveReturnGauge.source_mod11
#print axioms X07FiveReturnGauge.odd_width_source_dvd11
