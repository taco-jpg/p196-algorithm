import P196.Dynamics.RepunitQuotients.ShortReturns.Rows

/-! Canonical guarded sources with a palindromic interior of charge three modulo nine. -/

namespace PaperX07ShortReturns

open Agent120.Neutral MultiCounterJunction LatticeBand PaperX07Renewal

def sourceComplement (C : List Nat) : List Nat := [5] ++ (C ++ [0])
def seedDigits (C : List Nat) : List Nat := sourceComplement C ++ comp (sourceComplement C)
def seed (C : List Nat) : Nat := val 10 (seedDigits C)
def seedWidth (C : List Nat) : Nat := C.length + 2
def seedQuotient (C : List Nat) : Nat := 10 ^ seedWidth C - val 10 (sourceComplement C)

theorem complement_length (C : List Nat) : (sourceComplement C).length = seedWidth C := by
  simp [sourceComplement, seedWidth]

theorem complement_bounded (C : List Nat) (hC : ∀ d ∈ C, d < 10) :
    ∀ d ∈ sourceComplement C, d < 10 := by
  intro d hd
  simp only [sourceComplement, List.mem_append, List.mem_singleton] at hd
  rcases hd with h | h | h
  · omega
  · exact hC d h
  · omega

theorem complement_last (C : List Nat) : (sourceComplement C).getLast? = some 0 := by
  unfold sourceComplement
  rw [List.getLast?_append, List.getLast?_append]
  rfl

theorem seed_canonical (C : List Nat) (hC : ∀ d ∈ C, d < 10) : Canonical 10 (seedDigits C) := by
  refine ⟨?_, ?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · exact complement_bounded C hC d hd
    · exact comp_bounded _ d hd
  · unfold seedDigits comp
    rw [List.getLast?_append, List.getLast?_map, complement_last]
    decide

theorem seed_actual_digits (C : List Nat) (hC : ∀ d ∈ C, d < 10) :
    digits 10 (seed C) = seedDigits C := digits_val 10 (by omega) _ (seed_canonical C hC)

theorem zip_complement (C : List Nat) (hC : ∀ d ∈ C, d < 10) :
    List.zipWith (· + ·) C (comp C) = List.replicate C.length 9 := by
  induction C with
  | nil => rfl
  | cons c cs ih =>
      have hc := hC c (by simp)
      have ht : ∀ d ∈ cs, d < 10 := fun d hd => hC d (by simp [hd])
      have he : c + (9 - c) = 9 := by omega
      simpa only [comp, List.map_cons, List.zipWith_cons_cons, List.length_cons,
        List.replicate_succ, he] using congrArg (9 :: ·) (ih ht)

theorem seed_pairword (C : List Nat) (k : Nat) (hC : ∀ d ∈ C, d < 10)
    (hpal : C.reverse = C) (hlen : C.length = k + 1) :
    pairs (digits 10 (seed C)) = rowWord 0 k := by
  have hCR : compRev C = comp C := by simp [compRev, comp, ← List.map_reverse, hpal]
  have hhalf : List.zipWith (· + ·) (sourceComplement C) (compRev (sourceComplement C)) =
      [14] ++ (List.replicate (k + 1) 9 ++ [4]) := by
    unfold sourceComplement
    simp only [compRev_append]
    have h0 : compRev [0] = [9] := rfl
    have h5 : compRev [5] = [4] := rfl
    rw [h0, h5, List.append_assoc]
    rw [List.zipWith_append (by rfl : ([5] : List Nat).length = [9].length)]
    rw [List.zipWith_append (by rw [compRev_length]), hCR, zip_complement C hC, hlen]
    rfl
  have hh : half (shortRow 0) (List.replicate k false) =
      [14] ++ (List.replicate (k + 1) 9 ++ [4]) := by
    unfold half
    rw [short_blocks]
    simp [shortRow, List.replicate_succ]
  have hH : List.zipWith (· + ·) (sourceComplement C) (compRev (sourceComplement C)) =
      half (shortRow 0) (List.replicate k false) := hhalf.trans hh.symm
  have hs := zipWith_add_reverse_swap (sourceComplement C) (compRev (sourceComplement C))
    (by rw [compRev_length])
  have hR : List.zipWith (· + ·) (comp (sourceComplement C)) (sourceComplement C).reverse =
      (half (shortRow 0) (List.replicate k false)).reverse := by
    rw [← hH]
    simpa only [compRev, List.reverse_reverse] using hs
  rw [seed_actual_digits C hC]
  unfold seedDigits pairs
  rw [List.reverse_append, List.zipWith_append (by simp [comp_length])]
  change List.zipWith (· + ·) (sourceComplement C) (compRev (sourceComplement C)) ++
    List.zipWith (· + ·) (comp (sourceComplement C)) (sourceComplement C).reverse = _
  rw [hH, hR]
  rfl

theorem seed_factorization (C : List Nat) (hC : ∀ d ∈ C, d < 10) :
    seed C = (10 ^ seedWidth C - 1) * seedQuotient C := by
  have h := comp_value (sourceComplement C) (complement_bounded C hC)
  rw [complement_length] at h
  have hq : seedQuotient C = val 10 (comp (sourceComplement C)) + 1 := by unfold seedQuotient; omega
  rw [hq]
  unfold seed seedDigits
  rw [val_append, complement_length]
  have he : 10 ^ seedWidth C - 1 = val 10 (sourceComplement C) + val 10 (comp (sourceComplement C)) := by omega
  rw [he, ← h]
  simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

theorem seed_guard (C : List Nat) (hC : ∀ d ∈ C, d < 10) (hmod : C.sum % 9 = 3) :
    0 < seedQuotient C ∧ seedQuotient C < 10 ^ seedWidth C ∧ seedQuotient C % 9 = 2 := by
  have h := comp_value (sourceComplement C) (complement_bounded C hC)
  rw [complement_length] at h
  have hp : 0 < val 10 (sourceComplement C) := by change 0 < 5 + 10 * val 10 _; omega
  have hm : val 10 (sourceComplement C) % 9 = 8 := by
    rw [PaperLength.val_mod9]
    simp only [sourceComplement, Agent2Exterior.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]
    omega
  have hpow := ten_power_mod9 (seedWidth C)
  unfold seedQuotient
  omega

theorem seed_nonpal (C : List Nat) (hC : ∀ d ∈ C, d < 10) : ¬ IsPal 10 (seed C) := by
  intro hp
  unfold IsPal at hp
  rw [seed_actual_digits C hC] at hp
  have hh := congrArg List.head? hp
  simp [seedDigits, sourceComplement, comp, List.reverse_append] at hh

/-- At every positive interior length the paper specifies a palindromic interior of residue 3. -/
theorem middle_exists (k : Nat) : ∃ C : List Nat,
    C.length = k + 1 ∧ C.reverse = C ∧ (∀ d ∈ C, d < 10) ∧ C.sum % 9 = 3 := by
  by_cases he : k % 2 = 0
  · refine ⟨List.replicate (k / 2) 0 ++ ([3] ++ List.replicate (k / 2) 0), ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, List.length_singleton]; omega
    · simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
    · intro d hd
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.mem_nil_iff, or_false] at hd
      omega
    · simp [Agent2Exterior.sum_append]
  · refine ⟨List.replicate (k / 2) 0 ++ ([6, 6] ++ List.replicate (k / 2) 0), ?_, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]; omega
    · simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
    · intro d hd
      simp only [List.mem_append, List.mem_replicate, List.mem_cons, List.mem_nil_iff, or_false] at hd
      omega
    · simp [Agent2Exterior.sum_append]

end PaperX07ShortReturns
