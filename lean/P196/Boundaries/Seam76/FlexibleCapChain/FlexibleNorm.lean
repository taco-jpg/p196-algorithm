import P196.Boundaries.Seam76.ResetCaps.CapAcceptance

namespace N76FlexibleCaps

open Agent120.Neutral

set_option Elab.async false

/-- The two adjustable digits are at most8; each still resets the carry
independently of the actual carry from the middle. -/
def word (h b e v z : Nat) (M : List Nat) : List Nat :=
  [h, 10 * b + e] ++ (M ++ [v, z])

theorem word_length (h b e v z : Nat) (M : List Nat) :
    (word h b e v z M).length = M.length + 4 := by simp [word]

theorem word_bound (h b e v z : Nat) (M : List Nat)
    (hh : h ≤ 18) (hb : b ≤ 1) (he : e ≤ 8) (hv : v ≤ 8) (hz : z ≤ 8)
    (hM : ∀ x ∈ M, x ≤ 18) : ∀ x ∈ word h b e v z M, x ≤ 18 := by
  intro x hx
  simp only [word, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl) | hM' | rfl | rfl
  · exact hh
  · omega
  · exact hM x hM'
  · omega
  · omega

theorem low_norm (h b e v z l : Nat) (M : List Nat)
    (hh : h ≤ 18) (hb : b ≤ 1) (he : e ≤ 8) (hv : v ≤ 8) (hz : z ≤ 8)
    (hl : l ≤ 1) (hM : ∀ x ∈ M, x ≤ 18) :
    norm 10 (word h b e v z M) l =
      ([(h + l) % 10, (10 * b + e + (h + l) / 10) % 10] ++
        ((norm 10 M b).1 ++ [v + (norm 10 M b).2, z]), 0) := by
  have hp : (10 * b + e + (h + l) / 10) / 10 = b := by omega
  have hpre : norm 10 [h, 10 * b + e] l =
      ([(h + l) % 10, (10 * b + e + (h + l) / 10) % 10], b) := by
    simp only [norm, hp]
  have hc := norm_carry_le_one 10 (by decide) M b hM hb
  have hcdiv : (v + (norm 10 M b).2) / 10 = 0 := by omega
  have hcmod : (v + (norm 10 M b).2) % 10 = v + (norm 10 M b).2 := by omega
  have hzdiv : z / 10 = 0 := by omega
  have hzmod : z % 10 = z := by omega
  have htail : norm 10 [v, z] (norm 10 M b).2 =
      ([v + (norm 10 M b).2, z], 0) := by
    simp only [norm, hcdiv, hcmod, Nat.add_zero, hzdiv, hzmod]
  rw [word, norm_append, hpre]
  simp only [Prod.fst, Prod.snd]
  rw [norm_append, htail]

theorem high_norm (h b e v z r : Nat) (M : List Nat) :
    (hb : b ≤ 1) →
    (he : e ≤ 8) →
    (hv : v ≤ 8) →
    (hzr : z + r < 10) →
    (hM : ∀ x ∈ M, x ≤ 18) →
    (norm 10 (word h b e v z M).reverse r =
      ([z + r, v] ++ ((norm 10 M.reverse 0).1 ++
        [(10 * b + e + (norm 10 M.reverse 0).2) % 10, (h + b) % 10]),
        (h + b) / 10)) := fun _hb he hv hzr hM => by
  have hzrdiv : (z + r) / 10 = 0 := by omega
  have hzrmod : (z + r) % 10 = z + r := by omega
  have hvdiv : v / 10 = 0 := by omega
  have hvmod : v % 10 = v := by omega
  have hpre : norm 10 [z, v] r = ([z + r, v], 0) := by
    simp only [norm, hzrdiv, hzrmod, Nat.add_zero, hvdiv, hvmod]
  have hc := norm_carry_le_one 10 (by decide) M.reverse 0
    (fun x hx => hM x (List.mem_reverse.mp hx)) (by decide)
  have hp : (10 * b + e + (norm 10 M.reverse 0).2) / 10 = b := by omega
  have htail : norm 10 [10 * b + e, h] (norm 10 M.reverse 0).2 =
      ([(10 * b + e + (norm 10 M.reverse 0).2) % 10, (h + b) % 10], (h + b) / 10) := by
    simp only [norm, hp]
  have hrev : (word h b e v z M).reverse =
      [z, v] ++ (M.reverse ++ [10 * b + e, h]) := by
    simp [word, List.reverse_append, List.append_assoc]
  rw [hrev, norm_append, hpre]
  simp only [Prod.fst, Prod.snd]
  rw [norm_append, htail]

#print axioms word_length
#print axioms word_bound
#print axioms low_norm
#print axioms high_norm

end N76FlexibleCaps
