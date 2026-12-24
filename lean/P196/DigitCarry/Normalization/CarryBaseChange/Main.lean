import P196.Periodic.Bulk.TwoCell.Main

/-!
# Carry-preserving digit scaling between radices

Formalizes Section 1 of reports/digit-carry/base-change/binary-gauge-avalanche20k.md.
For B = k(b-1)+1, scaling every input digit by k preserves the entire
schoolbook carry history of one reverse-and-add step. Normalized digits
differ by the exact carry coboundary, and overflow appends the same digit 1.
This is a one-step statement, not conjugacy of complete orbits. The report's
affine RLE semantics and finite-horizon experiments are outside this module.
-/

namespace PaperCarryBaseChange

open Agent120.Neutral

def radix (b k : Nat) : Nat := k * (b - 1) + 1
def scale (k : Nat) (w : List Nat) : List Nat := w.map (k * ·)

theorem radix_ge_two (b k : Nat) (hb : 2 ≤ b) (hk : 1 ≤ k) : 2 ≤ radix b k := by
  have hp : 0 < k * (b - 1) := Nat.mul_pos (by omega) (by omega)
  unfold radix
  omega

theorem carry_preserved (b k q c : Nat) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hq : q ≤ 2 * (b - 1)) (hc : c ≤ 1) :
    (k * q + c) / radix b k = (q + c) / b := by
  by_cases hl : q < b - 1
  · have hm : k * q < k * (b - 1) := Nat.mul_lt_mul_of_pos_left hl (by omega)
    rw [Nat.div_eq_of_lt (show k * q + c < radix b k by unfold radix; omega),
      Nat.div_eq_of_lt (by omega)]
  · by_cases hn : q = b - 1
    · subst q
      rw [PaperTwoCell.neutral_carry b c hb hc]
      rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
      · exact Nat.div_eq_of_lt (by unfold radix; omega)
      · exact Nat.div_self (by have := radix_ge_two b k hb hk; omega)
    · have hqb : b ≤ q := by omega
      have hlo := Nat.mul_le_mul_left k hqb
      have hkb : k * b = k * (b - 1) + k := by
        calc
          k * b = k * ((b - 1) + 1) := by congr 1; omega
          _ = k * (b - 1) + k := by rw [Nat.mul_add, Nat.mul_one]
      rw [hkb] at hlo
      have hhi : k * q ≤ 2 * (k * (b - 1)) := by
        calc
          k * q ≤ k * (2 * (b - 1)) := Nat.mul_le_mul_left k hq
          _ = 2 * (k * (b - 1)) := by rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc]
      have h1 : (q + c) / b = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [h1]
      apply Nat.div_eq_of_lt_le
      · unfold radix; omega
      · unfold radix; omega

/-- Exact natural-number balance form of the signed carry coboundary. -/
theorem digit_balance (b k q c : Nat) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hq : q ≤ 2 * (b - 1)) (hc : c ≤ 1) :
    (k * q + c) % radix b k + (k - 1) * c =
      k * ((q + c) % b) + (k - 1) * ((q + c) / b) := by
  have hc' := PaperTwoCell.carry_bit b q c hb hq hc
  have hsmall := Nat.mod_add_div (q + c) b
  have hscaled := congrArg (fun n => k * n) hsmall
  have hlarge := Nat.mod_add_div (k * q + c) (radix b k)
  rw [carry_preserved b k q c hb hk hq hc] at hlarge
  have hkb : k * b = k * (b - 1) + k := by
    calc
      k * b = k * ((b - 1) + 1) := by congr 1; omega
      _ = k * (b - 1) + k := by rw [Nat.mul_add, Nat.mul_one]
  change k * ((q + c) % b + b * ((q + c) / b)) = k * (q + c) at hscaled
  have hdCases : (q + c) / b = 0 ∨ (q + c) / b = 1 := by
    rcases Nat.eq_zero_or_pos ((q + c) / b) with hd | hd
    · exact Or.inl hd
    · exact Or.inr (Nat.le_antisymm hc' hd)
  rcases hdCases with hd | hd <;>
  rcases (by omega : c = 0 ∨ c = 1) with he | he
  all_goals rw [hd] at hscaled hlarge ⊢
  all_goals simp only [Nat.mul_add, Nat.mul_zero, Nat.mul_one, he,
    Nat.add_zero, radix, hkb] at hscaled hlarge ⊢
  all_goals omega

/-- The paper's signed identity, with casts making the carry difference precise. -/
theorem digit_coboundary (b k q c : Nat) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (hq : q ≤ 2 * (b - 1)) (hc : c ≤ 1) :
    (((k * q + c) % radix b k : Nat) : Int) =
      (k : Int) * ((q + c) % b : Nat) +
        (k - 1 : Nat) * (((q + c) / b : Nat) - (c : Int)) := by
  have he := congrArg (fun n : Nat => (n : Int)) (digit_balance b k q c hb hk hq hc)
  simp only [Int.natCast_add, Int.natCast_mul] at he
  rw [Int.mul_sub]
  omega

/-- Initial carry followed by every actual outgoing carry. -/
def carryTrace (b : Nat) : List Nat → Nat → List Nat
  | [], c => [c]
  | q :: qs, c => c :: carryTrace b qs ((q + c) / b)

theorem carryTrace_preserved (b k : Nat) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (w : List Nat) (hw : ∀ q ∈ w, q ≤ 2 * (b - 1))
    (c : Nat) (hc : c ≤ 1) :
    carryTrace (radix b k) (scale k w) c = carryTrace b w c := by
  induction w generalizing c with
  | nil => rfl
  | cons q qs ih =>
    have hq := hw q List.mem_cons_self
    have htail : ∀ x ∈ qs, x ≤ 2 * (b - 1) := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    simp only [scale, List.map_cons, carryTrace]
    rw [carry_preserved b k q c hb hk hq hc]
    exact congrArg (c :: ·) (ih htail _ (PaperTwoCell.carry_bit b q c hb hq hc))

theorem final_carry_preserved (b k : Nat) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (w : List Nat) (hw : ∀ q ∈ w, q ≤ 2 * (b - 1))
    (c : Nat) (hc : c ≤ 1) :
    (norm (radix b k) (scale k w) c).2 = (norm b w c).2 := by
  induction w generalizing c with
  | nil => rfl
  | cons q qs ih =>
    have hq := hw q List.mem_cons_self
    have htail : ∀ x ∈ qs, x ≤ 2 * (b - 1) := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    simp only [scale, List.map_cons, norm]
    rw [carry_preserved b k q c hb hk hq hc]
    exact ih htail _ (PaperTwoCell.carry_bit b q c hb hq hc)

/-- Every actual normalized column satisfies the same exact correction identity. -/
theorem normalization_coboundary (b k : Nat) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (w : List Nat) (hw : ∀ q ∈ w, q ≤ 2 * (b - 1))
    (c : Nat) (hc : c ≤ 1) (i : Nat) (hi : i < w.length) :
    ((norm (radix b k) (scale k w) c).1).getD i 0 +
        (k - 1) * (carryTrace b w c).getD i 0 =
      k * ((norm b w c).1).getD i 0 +
        (k - 1) * (carryTrace b w c).getD (i + 1) 0 := by
  induction w generalizing c i with
  | nil => simp at hi
  | cons q qs ih =>
    have hq := hw q List.mem_cons_self
    have htail : ∀ x ∈ qs, x ≤ 2 * (b - 1) := fun x hx => hw x (List.mem_cons_of_mem _ hx)
    cases i with
    | zero =>
      simp only [scale, List.map_cons, norm, carryTrace, List.getD_cons_zero,
        List.getD_cons_succ]
      cases qs <;> simpa only [carryTrace, List.getD_cons_zero] using
        digit_balance b k q c hb hk hq hc
    | succ i =>
      simp only [scale, List.map_cons, norm, carryTrace, List.getD_cons_succ]
      rw [carry_preserved b k q c hb hk hq hc]
      exact ih htail _ (PaperTwoCell.carry_bit b q c hb hq hc) i (by simpa using hi)

/-- Scaling the input digits scales the actual mirrored pair coefficients. -/
theorem pairs_scale (k : Nat) (D : List Nat) : pairs (scale k D) = scale k (pairs D) := by
  simp only [pairs, scale, ← List.map_reverse, List.zipWith_map, List.map_zipWith]
  simp only [Nat.mul_add]

private theorem zip_bound (b : Nat) (X Y : List Nat)
    (hX : ∀ d ∈ X, d < b) (hY : ∀ d ∈ Y, d < b) :
    ∀ q ∈ List.zipWith (· + ·) X Y, q ≤ 2 * (b - 1) := by
  induction X generalizing Y with
  | nil => simp
  | cons a xs ih =>
    cases Y with
    | nil => simp
    | cons d ys =>
      intro q hq
      simp only [List.zipWith_cons_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · have ha := hX a List.mem_cons_self
        have hd := hY d List.mem_cons_self
        omega
      · exact ih ys (fun x hx => hX x (List.mem_cons_of_mem _ hx))
          (fun y hy => hY y (List.mem_cons_of_mem _ hy)) q hq

theorem pairs_bound (b : Nat) (D : List Nat) (hD : ∀ d ∈ D, d < b) :
    ∀ q ∈ pairs D, q ≤ 2 * (b - 1) :=
  zip_bound b D D.reverse hD (fun d hd => hD d (List.mem_reverse.mp hd))

theorem scale_canonical (b k : Nat) (hk : 1 ≤ k) (D : List Nat)
    (hD : Canonical b D) : Canonical (radix b k) (scale k D) := by
  constructor
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have hb := hD.1 d hd
    have he := Nat.mul_le_mul_left k (show d ≤ b - 1 by omega)
    unfold radix
    omega
  · simp only [scale, List.getLast?_map]
    cases hl : D.getLast? with
    | none => simp
    | some d =>
      have hd : d ≠ 0 := by
        intro he
        exact hD.2 (by simpa [he] using hl)
      have hp : k * d ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by omega) (by omega))
      simpa using hp

/-- Whole carry histories for the genuine mirrored pair words of input digits. -/
theorem reverse_add_carry_history (b k : Nat) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (D : List Nat) (hD : ∀ d ∈ D, d < b) :
    carryTrace (radix b k) (pairs (scale k D)) 0 = carryTrace b (pairs D) 0 := by
  rw [pairs_scale]
  exact carryTrace_preserved b k hb hk (pairs D) (pairs_bound b D hD) 0 (by decide)

theorem reverse_add_final_carry (b k : Nat) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (D : List Nat) (hD : ∀ d ∈ D, d < b) :
    (norm (radix b k) (pairs (scale k D)) 0).2 = (norm b (pairs D) 0).2 := by
  rw [pairs_scale]
  exact final_carry_preserved b k hb hk (pairs D) (pairs_bound b D hD) 0 (by decide)

theorem reverse_add_digit_coboundary (b k : Nat) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (D : List Nat) (hD : ∀ d ∈ D, d < b) (i : Nat) (hi : i < D.length) :
    ((norm (radix b k) (pairs (scale k D)) 0).1).getD i 0 +
        (k - 1) * (carryTrace b (pairs D) 0).getD i 0 =
      k * ((norm b (pairs D) 0).1).getD i 0 +
        (k - 1) * (carryTrace b (pairs D) 0).getD (i + 1) 0 := by
  rw [pairs_scale]
  exact normalization_coboundary b k hb hk (pairs D) (pairs_bound b D hD) 0 (by decide)
    i (by simpa [pairs] using hi)

/-- Direct bridge to the ordinary integer reverse-and-add operation. -/
theorem reverse_add_value (b k : Nat) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (D : List Nat) (hD : Canonical b D) :
    step (radix b k) (val (radix b k) (scale k D)) =
      val (radix b k) (norm (radix b k) (pairs (scale k D)) 0).1 +
        radix b k ^ D.length * (norm b (pairs D) 0).2 := by
  rw [step_eq_val_pairs (radix b k) (radix_ge_two b k hb hk),
    digits_val (radix b k) (radix_ge_two b k hb hk) _ (scale_canonical b k hk D hD)]
  have he := norm_val (radix b k) (pairs (scale k D)) 0
  rw [reverse_add_final_carry b k hb hk D hD.1] at he
  simpa [pairs, scale] using he.symm

/-- Schoolbook output appends a literal 1 whenever the carry bit is nonzero. -/
def output (b : Nat) (w : List Nat) : List Nat :=
  let z := norm b w 0
  if z.2 = 0 then z.1 else z.1 ++ [1]

theorem output_overflow_same (b k : Nat) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (w : List Nat) (hw : ∀ q ∈ w, q ≤ 2 * (b - 1)) :
    output (radix b k) (scale k w) =
      (if (norm b w 0).2 = 0 then (norm (radix b k) (scale k w) 0).1
       else (norm (radix b k) (scale k w) 0).1 ++ [1]) := by
  dsimp only [output]
  rw [final_carry_preserved b k hb hk w hw 0 (by decide)]

theorem output_lengths_same (b k : Nat) (hb : 2 ≤ b) (hk : 1 ≤ k)
    (w : List Nat) (hw : ∀ q ∈ w, q ≤ 2 * (b - 1)) :
    (output (radix b k) (scale k w)).length = (output b w).length := by
  rw [output_overflow_same b k hb hk w hw]
  by_cases h0 : (norm b w 0).2 = 0 <;> simp [output, h0, norm_length, scale]

theorem output_length (b : Nat) (hb : 2 ≤ b) (w : List Nat)
    (hw : ∀ q ∈ w, q ≤ 2 * (b - 1)) :
    (output b w).length = w.length + (norm b w 0).2 := by
  have hg := norm_carry_le_one b (by omega) w 0 hw (by decide)
  by_cases h0 : (norm b w 0).2 = 0
  · simp [output, h0, norm_length]
  · have h1 : (norm b w 0).2 = 1 := by omega
    simp [output, h0, h1, norm_length]

end PaperCarryBaseChange

#print axioms PaperCarryBaseChange.carry_preserved
#print axioms PaperCarryBaseChange.digit_coboundary
#print axioms PaperCarryBaseChange.carryTrace_preserved
#print axioms PaperCarryBaseChange.normalization_coboundary
#print axioms PaperCarryBaseChange.pairs_scale
#print axioms PaperCarryBaseChange.output_lengths_same
#print axioms PaperCarryBaseChange.reverse_add_value
