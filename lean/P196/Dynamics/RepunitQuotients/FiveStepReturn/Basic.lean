import P196.Bands.MultiCounterJunction.Step

/-!
A five-addition decimal return, uniform in the width parameter.
This is a finite bridge theorem, not an infinite Lychrel certificate.
All digit lists below are least significant first.
-/

namespace X07FiveReturn

open Agent120.Neutral LatticeBand MultiCounterJunction

def row : Nat → MState
  | 0 => ⟨[10,14,9], [([9], [4,8])], none⟩
  | 1 => ⟨[1,6,4], [([9], [14,12])], some 16⟩
  | 2 => ⟨[2,12,9], [([9], [9,6])], some 14⟩
  | 3 => ⟨[5,4,9], [([9], [9,14])], some 8⟩
  | 4 => ⟨[10,9,9], [([9], [9,8])], some 18⟩
  | _ => ⟨[1,0,9], [([9], [9,18,17])], none⟩

def phase (i n : Nat) : Nat := val 10 (evalTmpl (row i) [n])

theorem phase0 (n : Nat) : ¬ IsPal 10 (phase 0 n) ∧ step 10 (phase 0 n) = phase 1 n := by
  exact stepAligned_sound (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) [n] rfl

theorem phase1 (n : Nat) : ¬ IsPal 10 (phase 1 n) ∧ step 10 (phase 1 n) = phase 2 n := by
  exact stepAligned_sound (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) [n] rfl

theorem phase2 (n : Nat) : ¬ IsPal 10 (phase 2 n) ∧ step 10 (phase 2 n) = phase 3 n := by
  exact stepAligned_sound (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) [n] rfl

theorem phase3 (n : Nat) : ¬ IsPal 10 (phase 3 n) ∧ step 10 (phase 3 n) = phase 4 n := by
  exact stepAligned_sound (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) [n] rfl

theorem phase4_nonpal (n : Nat) : ¬ IsPal 10 (phase 4 n) := by
  exact (stepAligned_sound (b := 10) (st := row 4) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) [n] rfl).1

def lowHalf (n : Nat) : List Nat := [2,5,0] ++ List.replicate n 0 ++ [0,1]
def highHalf (n : Nat) : List Nat := [8,9,9] ++ List.replicate n 9 ++ [4,7]
def sourceDigits (n : Nat) : List Nat := lowHalf n ++ (highHalf n).reverse
def seed (n : Nat) : Nat := val 10 (sourceDigits n)

theorem source_canonical (n : Nat) : Canonical 10 (sourceDigits n) := by
  constructor
  · intro d hd
    simp [sourceDigits, lowHalf, highHalf, List.mem_append, List.mem_replicate] at hd
    omega
  · have ht : (sourceDigits n).getLast? = some 8 := by
      rw [sourceDigits, List.getLast?_append, List.getLast?_reverse]
      rfl
    rw [ht]
    decide

theorem rp_singleton (a n : Nat) : rp [a] n = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rp_succ, ih, List.replicate_succ]

theorem half_length (n : Nat) : (lowHalf n).length = (highHalf n).length := by
  simp [lowHalf, highHalf]

theorem half_sums (n : Nat) :
    List.zipWith (· + ·) (lowHalf n) (highHalf n) = evalHalf (row 0) [n] := by
  unfold lowHalf highHalf
  rw [List.zipWith_append (by simp : ([2,5,0] ++ List.replicate n 0).length =
      ([8,9,9] ++ List.replicate n 9).length)]
  rw [List.zipWith_append (by decide : ([2,5,0] : List Nat).length = [8,9,9].length)]
  simp [List.zipWith_replicate, evalHalf, evalSegs, row, rp_singleton, List.append_assoc]

theorem source_pairs (n : Nat) : pairs (sourceDigits n) = evalTmpl (row 0) [n] := by
  unfold sourceDigits pairs
  rw [List.reverse_append, List.reverse_reverse,
    List.zipWith_append (half_length n),
    zipWith_add_reverse_swap (lowHalf n) (highHalf n) (half_length n), half_sums]
  rfl

theorem first_step (n : Nat) : step 10 (seed n) = phase 0 n := by
  rw [step_eq_val_pairs 10 (by decide)]
  unfold seed
  rw [digits_val 10 (by decide) _ (source_canonical n), source_pairs]
  rfl

theorem seed_nonpal (n : Nat) : ¬ IsPal 10 (seed n) := by
  unfold IsPal seed
  rw [digits_val 10 (by decide) _ (source_canonical n)]
  intro h
  have hh := congrArg List.head? h
  simp [sourceDigits, lowHalf, highHalf, List.reverse_append] at hh

theorem five_step_return (n : Nat) : orbit 10 (seed n) 5 = phase 4 n := by
  simp only [orbit_succ, orbit, first_step, (phase0 n).2, (phase1 n).2,
    (phase2 n).2, (phase3 n).2]

theorem all_bridge_states_nonpal (n t : Nat) (ht : t ≤ 5) :
    ¬ IsPal 10 (orbit 10 (seed n) t) := by
  have h : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact seed_nonpal n
  · simpa only [orbit, first_step] using (phase0 n).1
  · simpa only [orbit, first_step, (phase0 n).2] using (phase1 n).1
  · simpa only [orbit, first_step, (phase0 n).2, (phase1 n).2] using (phase2 n).1
  · simpa only [orbit, first_step, (phase0 n).2, (phase1 n).2, (phase2 n).2] using (phase3 n).1
  · simpa only [five_step_return] using phase4_nonpal n


theorem value_nines (n : Nat) : val 10 (List.replicate n 9) + 1 = 10^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [List.replicate_succ, val_cons, Nat.pow_succ]
      omega

theorem value_zeros (n : Nat) : val 10 (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem seed_formula (n : Nat) :
    seed n = (10^(n+5)-1) * (9*10^(n+4)-52) := by
  have hv := value_nines n
  have hp : 0 < 10^n := Nat.pow_pos (by decide)
  unfold seed sourceDigits lowHalf highHalf
  simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.append_assoc]
  simp [val_append, value_zeros, Nat.pow_add]
  have hA : 10^n * 100000 - 1 = val 10 (List.replicate n 9) * 100000 + 99999 := by omega
  have hB : 9 * (10^n * 10000) - 52 = val 10 (List.replicate n 9) * 90000 + 89948 := by omega
  rw [hA, hB, ← hv]
  simp only [Nat.mul_add, Nat.add_mul]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  omega

theorem endpoint_formula (n : Nat) :
    phase 4 n = (10^(n+6)-1) * (11*10^(n+4)) := by
  have hv := value_nines n
  unfold phase evalTmpl evalHalf evalSegs
  simp [row, evalSegs, optList, rp_singleton, List.reverse_append, val_append, Nat.pow_add]
  have hA : 10^n * 1000000 - 1 = val 10 (List.replicate n 9) * 1000000 + 999999 := by omega
  rw [hA, ← hv]
  simp only [Nat.mul_add, Nat.add_mul]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  omega

theorem return_arithmetic (n : Nat) :
    orbit 10 ((10^(n+5)-1) * (9*10^(n+4)-52)) 5 =
      (10^(n+6)-1) * (11*10^(n+4)) := by
  rw [← seed_formula, five_step_return, endpoint_formula]

theorem return_all_h (h : Nat) (hh : 5 ≤ h) :
    orbit 10 ((10^h-1) * (9*10^(h-1)-52)) 5 =
      (10^(h+1)-1) * (11*10^(h-1)) := by
  have h0 : h-5+5 = h := by omega
  have h1 : h-5+4 = h-1 := by omega
  have h2 : h-5+6 = h+1 := by omega
  simpa only [h0, h1, h2] using return_arithmetic (h-5)

theorem return_all_h_nonpal (h t : Nat) (hh : 5 ≤ h) (ht : t ≤ 5) :
    ¬ IsPal 10 (orbit 10 ((10^h-1) * (9*10^(h-1)-52)) t) := by
  have h0 : h-5+5 = h := by omega
  have h1 : h-5+4 = h-1 := by omega
  simpa only [seed_formula, h0, h1] using all_bridge_states_nonpal (h-5) t ht

end X07FiveReturn

#print axioms X07FiveReturn.five_step_return
#print axioms X07FiveReturn.all_bridge_states_nonpal
#print axioms X07FiveReturn.return_all_h
#print axioms X07FiveReturn.return_all_h_nonpal
