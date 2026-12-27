import P196.Foundations.LychrelDigitSums

/-!
# The two smallest nonfull A0 widths are impossible on the original196 orbit

Reflection fixes the complete paired-word mass at widths 2*m+9 and
2*m+10 to66. Its positional value is therefore0 modulo3. The existing
step_mod9 theorem gives the nonzero-modulo3 invariant of the original196
orbit. No finite orbit computation is used.
The separate full first-hit consumer retains every premise and the SAME d/e
witnesses. This core imports only Foundation.
-/
namespace Direct196Overflow.AZeroMinimumWidthResidueCore

open Lychrel196 DecimalDigits FoldedDecimal DecimalMass

set_option autoImplicit false
set_option Elab.async false

private theorem range_prefix_value (q : Nat → Nat) (k : Nat) (w : List Nat)
    (hp : (List.range k).map q = w) (i : Nat) (hi : i < k) :
    q i = w.getD i 0 := by
  have hv : ((List.range k).map q).getD i 0 = q i := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_map, hi]
  exact hv.symm.trans (congrArg (fun a : List Nat => a.getD i 0) hp)

private def listMass : List Nat → Nat
  | [] => 0
  | a :: w => a + listMass w

private theorem listMass_zero_run (m : Nat) (w : List Nat) :
    listMass (List.replicate m 0 ++ w) = listMass w := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simpa only [List.replicate_succ, List.cons_append, listMass,
        Nat.zero_add] using ih

private theorem wordSum_getD (w : List Nat) :
    wordSum (fun i => w.getD i 0) w.length = listMass w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      change wordSum (fun i => (a :: w).getD i 0) (w.length + 1) =
        a + listMass w
      rw [wordSum_shift]
      change a + wordSum (fun i => w.getD i 0) w.length =
        a + listMass w
      exact congrArg (fun n => a + n) ih

private theorem prefix_wordSum (q : Nat → Nat) (k : Nat) (w : List Nat)
    (hp : (List.range k).map q = w) (hlen : w.length = k) :
    wordSum q k = listMass w := by
  calc
    wordSum q k = wordSum (fun i => w.getD i 0) k :=
      wordSum_congr q (fun i => w.getD i 0) k
        (fun i hi => range_prefix_value q k w hp i hi)
    _ = listMass w := by
      rw [← hlen]
      exact wordSum_getD w

private theorem target_prefix_mass (q : Nat → Nat) (m : Nat)
    (hp : (List.range (m + 5)).map q = (11 :: 0 :: 11 :: (List.replicate m 0 ++ [11, 0]))) :
    wordSum q (m + 5) = 33 := by
  have hlen : ((11 :: 0 :: 11 :: (List.replicate m 0 ++ [11, 0]))).length = m + 5 := by
    simp only [List.length_cons, List.length_append,
      List.length_replicate, List.length_nil]
    omega
  have hm := prefix_wordSum q (m + 5) ((11 :: 0 :: 11 :: (List.replicate m 0 ++ [11, 0]))) hp hlen
  have hv : listMass ((11 :: 0 :: 11 :: (List.replicate m 0 ++ [11, 0]))) = 33 := by
    change 11 + (0 + (11 + listMass (List.replicate m 0 ++ [11,0]))) = 33
    rw [listMass_zero_run] <;> rfl
  exact hm.trans hv

private theorem target_centre_zero (q : Nat → Nat) (m : Nat)
    (hp : (List.range (m + 5)).map q = (11 :: 0 :: 11 :: (List.replicate m 0 ++ [11, 0]))) :
    q (m + 4) = 0 := by
  have hv := range_prefix_value q (m + 5)
    ((11 :: 0 :: 11 :: (List.replicate m 0 ++ [11, 0]))) hp (m + 4) (by omega)
  have hz : ((11 :: 0 :: 11 :: (List.replicate m 0 ++ [11, 0]))).getD (m + 4) 0 = 0 := by
    change (List.replicate m 0 ++ [11,0]).getD (m + 1) 0 = 0
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp)]
    rw [List.length_replicate, show m + 1 - m = 1 by omega] <;> rfl
  exact hv.trans hz

private theorem mass_split (q : Nat → Nat) (a k : Nat) :
    wordSum q (a + k) =
      wordSum q a + wordSum (fun i => q (a + i)) k := by
  induction k with
  | zero => simp only [Nat.add_zero, wordSum]
  | succ k ih =>
      change wordSum q (a + k) + q (a + k) =
        wordSum q a + (wordSum (fun i => q (a + i)) k + q (a + k))
      rw [ih]
      omega

private theorem symmetric_even_mass (q : Nat → Nat) (h : Nat)
    (hs : ∀ i, i < 2 * h → q i = q (2 * h - 1 - i)) :
    wordSum q (2 * h) = 2 * wordSum q h := by
  have htail : wordSum (fun i => q (h + i)) h =
      wordSum (reflected q h) h := by
    apply wordSum_congr
    intro i hi
    have hh := hs (h + i) (by omega)
    simpa only [reflected,
      show 2 * h - 1 - (h + i) = h - 1 - i by omega] using hh
  have hsplit := mass_split q h h
  rw [show h + h = 2 * h by omega, htail, wordSum_reflected] at hsplit
  omega

private theorem symmetric_odd_mass (q : Nat → Nat) (h : Nat)
    (hs : ∀ i, i < 2 * h + 1 → q i = q (2 * h + 1 - 1 - i)) :
    wordSum q (2 * h + 1) = 2 * wordSum q h + q h := by
  have htail : wordSum (fun i => q (h + 1 + i)) h =
      wordSum (reflected q h) h := by
    apply wordSum_congr
    intro i hi
    have hh := hs (h + 1 + i) (by omega)
    simpa only [reflected,
      show 2 * h + 1 - 1 - (h + 1 + i) = h - 1 - i by omega] using hh
  have hsplit := mass_split q (h + 1) h
  rw [show h + 1 + h = 2 * h + 1 by omega, htail,
    wordSum_reflected] at hsplit
  change wordSum q (2 * h + 1) =
    (wordSum q h + q h) + wordSum q h at hsplit
  omega

private theorem boundary_mass (q : Nat → Nat) (L m : Nat)
    (hs : ∀ i, i < L → q i = q (L - 1 - i))
    (hp : (List.range (m + 5)).map q = (11 :: 0 :: 11 :: (List.replicate m 0 ++ [11, 0])))
    (hwidth : L = 2 * m + 9 ∨ L = 2 * m + 10) :
    wordSum q L = 66 := by
  have hprefix := target_prefix_mass q m hp
  rcases hwidth with rfl | rfl
  · have hcentre := target_centre_zero q m hp
    have hhalf : wordSum q (m + 4) = 33 := by
      change wordSum q (m + 4) + q (m + 4) = 33 at hprefix
      omega
    have hsym : ∀ i, i < 2 * (m + 4) + 1 →
        q i = q (2 * (m + 4) + 1 - 1 - i) := by
      simpa only [show 2 * (m + 4) + 1 = 2 * m + 9 by omega] using hs
    have hm := symmetric_odd_mass q (m + 4) hsym
    rw [hhalf, hcentre] at hm
    simpa only [show 2 * (m + 4) + 1 = 2 * m + 9 by omega,
      Nat.reduceMul, Nat.add_zero] using hm
  · have hsym : ∀ i, i < 2 * (m + 5) →
        q i = q (2 * (m + 5) - 1 - i) := by
      simpa only [show 2 * (m + 5) = 2 * m + 10 by omega] using hs
    have hm := symmetric_even_mass q (m + 5) hsym
    rw [hprefix] at hm
    simpa only [show 2 * (m + 5) = 2 * m + 10 by omega,
      Nat.reduceMul] using hm

private theorem ten_pow_mod_three (k : Nat) : 10 ^ k % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simpa only [Nat.pow_succ, Nat.mul_mod, ih] using
        (show (1 * (10 % 3)) % 3 = 1 by decide)

private theorem value_mod_three (q : Nat → Nat) (L : Nat) :
    value q L % 3 = wordSum q L % 3 := by
  induction L with
  | zero => rfl
  | succ L ih =>
      change (value q L + q L * 10 ^ L) % 3 =
        (wordSum q L + q L) % 3
      simp only [Nat.add_mod, Nat.mul_mod, ih, ten_pow_mod_three,
        Nat.mul_one, Nat.mod_mod]

private theorem step_mod_three (n : Nat) :
    step n % 3 = (2 * n) % 3 := by
  have h := congrArg (fun x : Nat => x % 3) (Lychrel196.step_mod9 n)
  simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 9)] using h

private theorem orbit196_mod_three_ne_zero (t : Nat) :
    orbit 196 t % 3 ≠ 0 := by
  induction t with
  | zero => decide
  | succ t ih =>
      change step (orbit 196 t) % 3 ≠ 0
      rw [step_mod_three, Nat.mul_mod]
      have hb : orbit 196 t % 3 < 3 := Nat.mod_lt _ (by decide)
      have hc : orbit 196 t % 3 = 1 ∨ orbit 196 t % 3 = 2 := by omega
      rcases hc with hc | hc <;> rw [hc] <;> decide

/-- A canonical original196 row cannot realize either of the two widths.
The conclusion uses the complete paired word, not its prefix alone. -/
theorem actual_A0_boundary_impossible (t L m : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : (List.range (m + 5)).map (columnSum d L) = (11 :: 0 :: 11 :: (List.replicate m 0 ++ [11, 0])))
    (hwidth : L = 2 * m + 9 ∨ L = 2 * m + 10) : False := by
  have hmass := boundary_mass (columnSum d L) L m
    (columnSum_symmetric d L) hp hwidth
  have hv : value (columnSum d L) L % 3 = 0 := by
    simpa only [hmass] using value_mod_three (columnSum d L) L
  have hstep := step_eq_word_value (orbit 196 t) d (columnSum d L) L
    hcan (fun _ _ => rfl)
  change orbit 196 (t + 1) = value (columnSum d L) L at hstep
  have hzero : orbit 196 (t + 1) % 3 = 0 := by
    rw [hstep]
    exact hv
  exact orbit196_mod_three_ne_zero (t + 1) hzero

/-- Strengthen the already-retained nonfull A0 bound on the SAME row.
No age, palindrome, or predecessor-occurrence hypothesis is added. -/
theorem actual_A0_strict_width (t L m : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hp : (List.range (m + 5)).map (columnSum d L) = (11 :: 0 :: 11 :: (List.replicate m 0 ++ [11, 0])))
    (hwide : 2 * m + 9 ≤ L) : 2 * m + 11 ≤ L := by
  by_cases h : 2 * m + 11 ≤ L
  · exact h
  · have hwidth : L = 2 * m + 9 ∨ L = 2 * m + 10 := by omega
    exact False.elim (actual_A0_boundary_impossible t L m d hcan hp hwidth)

#print axioms actual_A0_boundary_impossible
#print axioms actual_A0_strict_width

end Direct196Overflow.AZeroMinimumWidthResidueCore
