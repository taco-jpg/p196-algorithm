import P196.DigitCarry.Charges.FoldedWordsMod11.Rooted

/-! N09's two-band length/mass obstruction, connected to the repository's
ordinary numeric reverse-and-add orbit. The clock hypothesis is the exact
canonical digit-length gain of its stated physical overflow schedule.
-/

namespace PaperLength

open Agent120.Neutral PaperMod11

def pairWord (n : Nat) : List Nat := pairs (digits 10 n)

theorem pairWord_length (n : Nat) :
    (pairWord n).length = (digits 10 n).length := by simp [pairWord, pairs]

theorem val_mod9 (D : List Nat) : val 10 D % 9 = D.sum % 9 := by
  induction D with
  | nil => rfl
  | cons d ds ih =>
    simp only [val, List.sum_cons]
    omega

theorem reverse_mod9 (n : Nat) : revNat 10 n % 9 = n % 9 := by
  have h := val_mod9 (digits 10 n)
  rw [val_digits 10 (by decide)] at h
  have hr := val_mod9 (digits 10 n).reverse
  rw [Agent2Exterior.sum_reverse] at hr
  exact hr.trans h.symm

theorem step_mod9 (n : Nat) : step 10 n % 9 = (2 * n) % 9 := by
  have h := reverse_mod9 n
  unfold step
  omega

theorem six_steps_mod9 (n : Nat) : orbit 10 n 6 % 9 = n % 9 := by
  have h (i : Nat) : orbit 10 n (i + 1) % 9 = (2 * orbit 10 n i) % 9 :=
    step_mod9 _
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  have h5 := h 5
  simp only [Nat.reduceAdd] at h0 h1 h2 h3 h4 h5
  change step 10 n % 9 = (2 * n) % 9 at h0
  change orbit 10 n 1 % 9 = (2 * n) % 9 at h0
  omega

theorem six_multiple_mod9 (n r : Nat) : orbit 10 n (6 * r) % 9 = n % 9 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.mul_succ, orbit_add, six_steps_mod9, ih]

theorem epoch_mod9 (n r : Nat) : orbit 10 n (120 * r) % 9 = n % 9 := by
  have h := six_multiple_mod9 n (20 * r)
  have he : 6 * (20 * r) = 120 * r := by omega
  rwa [he] at h

theorem pairWord_mass_mod9 (n : Nat) : (pairWord n).sum % 9 = (2 * n) % 9 := by
  have h := val_mod9 (digits 10 n)
  rw [val_digits 10 (by decide)] at h
  unfold pairWord pairs
  rw [Agent2Exterior.sum_zipWith_add _ _ (by simp), Agent2Exterior.sum_reverse]
  omega

theorem pairWord_epoch_mass (n r : Nat) :
    (pairWord (orbit 10 n (120 * r))).sum % 9 = (pairWord n).sum % 9 := by
  rw [pairWord_mass_mod9, pairWord_mass_mod9]
  have h := epoch_mod9 n r
  omega

theorem sum_copies (W : List Nat) (q : Nat) : (copies W q).sum = W.sum * q := by
  induction q with
  | zero => simp
  | succ q ih => simp [copies_succ, Agent2Exterior.sum_append, ih, Nat.mul_succ, Nat.add_comm]

theorem rooted_length (B W J U C : List Nat) (q k : Nat) :
    (rooted B W J U C q k).length =
      2 * (B.length + W.length * q + J.length + U.length * k) + C.length := by
  simp only [rooted, folded, List.length_append, List.length_reverse, LatticeBand.length_rp]
  omega

theorem rooted_mass (B W J U C : List Nat) (q k : Nat) :
    (rooted B W J U C q k).sum =
      2 * (B.sum + W.sum * q + J.sum + U.sum * k) + C.sum := by
  simp only [rooted, folded, Agent2Exterior.sum_append, Agent2Exterior.sum_reverse, sum_copies]
  omega

/-- Telescoping the exact 1000 overflow clock, without a finite replay. -/
theorem clock_1000_length (width : Nat → Nat) (blocks : Nat)
    (hstep : ∀ t, t < 4 * blocks →
      width (t + 1) = width t + if t % 4 = 0 then 1 else 0) :
    width (4 * blocks) = width 0 + blocks := by
  induction blocks with
  | zero => simp
  | succ b ih =>
    have hp := ih (by intro t ht; apply hstep; omega)
    have h0 := hstep (4 * b) (by omega)
    have h1 := hstep (4 * b + 1) (by omega)
    have h2 := hstep (4 * b + 2) (by omega)
    have h3 := hstep (4 * b + 3) (by omega)
    have hm0 : 4 * b % 4 = 0 := by omega
    have hm1 : (4 * b + 1) % 4 ≠ 0 := by omega
    have hm2 : (4 * b + 2) % 4 ≠ 0 := by omega
    have hm3 : (4 * b + 3) % 4 ≠ 0 := by omega
    simp only [hm0, hm1, hm2, hm3, if_pos, if_neg, if_true, if_false, Nat.add_assoc,
      Nat.reduceAdd, Nat.add_zero] at h0 h1 h2 h3
    rw [Nat.mul_succ]
    omega

/-- Full N09 return obstruction for actual numeric reverse-add endpoints.
Counter changes are signed; depleting as well as growing bands are covered. -/
theorem n09_numeric_return_gates (n q k q' k' r : Nat) (J U C : List Nat)
    (hUlen : U.length = 3) (hUmass : U.sum = 27)
    (hsource : pairWord n = rooted B34 W9 J U C q k)
    (htarget : pairWord (orbit 10 n (120 * r)) = rooted B34 W9 J U C q' k')
    (hclock : (digits 10 (orbit 10 n (120 * r))).length =
      (digits 10 n).length + 30 * r) :
    3 * ((q' : Int) - q) + ((k' : Int) - k) = 5 * (r : Int) ∧
      ((q' : Int) - q) % 3 = 0 := by
  have hlenS := congrArg List.length hsource
  have hlenT := congrArg List.length htarget
  rw [pairWord_length, rooted_length, hUlen] at hlenS hlenT
  have hm := pairWord_epoch_mass n r
  rw [hsource, htarget, rooted_mass, rooted_mass, hUmass] at hm
  have hBlen : B34.length = 34 := by decide
  have hWlen : W9.length = 9 := by decide
  have hWmass : W9.sum = 60 := by decide
  rw [hBlen, hWlen] at hlenS hlenT
  rw [hWmass] at hm
  omega

/-- N09 with the original phasewise physical overflow-clock premise. -/
theorem n09_clocked_numeric_return (n q k q' k' r : Nat) (J U C : List Nat)
    (hUlen : U.length = 3) (hUmass : U.sum = 27)
    (hsource : pairWord n = rooted B34 W9 J U C q k)
    (htarget : pairWord (orbit 10 n (120 * r)) = rooted B34 W9 J U C q' k')
    (hclock : ∀ t, t < 120 * r →
      (digits 10 (orbit 10 n (t + 1))).length =
      (digits 10 (orbit 10 n t)).length + if t % 4 = 0 then 1 else 0) :
    3 * ((q' : Int) - q) + ((k' : Int) - k) = 5 * (r : Int) ∧
      ((q' : Int) - q) % 3 = 0 := by
  apply n09_numeric_return_gates n q k q' k' r J U C hUlen hUmass hsource htarget
  have he : 4 * (30 * r) = 120 * r := by omega
  have hl := clock_1000_length (fun t => (digits 10 (orbit 10 n t)).length) (30 * r)
    (by intro t ht; apply hclock; omega)
  simpa [he, orbit] using hl

/-- The equivalent unique signed parameterization in N09. -/
theorem n09_parameterization (dq dk r : Int)
    (hlen : 3 * dq + dk = 5 * r) (hmass : dq % 3 = 0) :
    ∃ s : Int, (dq = 3 * s ∧ dk = 5 * r - 9 * s) ∧
      ∀ t : Int, (dq = 3 * t ∧ dk = 5 * r - 9 * t) → t = s := by
  refine ⟨dq / 3, ⟨?_, ?_⟩, ?_⟩ <;> omega

theorem n09_first_positive_clock (dq dk r : Int)
    (hlen : 3 * dq + dk = 5 * r) (hmass : dq % 3 = 0)
    (hq : 0 < dq) (hk : 0 < dk) : 2 ≤ r := by omega

theorem n09_positive_clock_240_unique (dq dk : Int)
    (hlen : 3 * dq + dk = 10) (hmass : dq % 3 = 0)
    (hq : 0 < dq) (hk : 0 < dk) : dq = 3 ∧ dk = 1 := by omega

theorem n09_clock_120_nonnegative_unique (dq dk : Int)
    (hlen : 3 * dq + dk = 5) (hmass : dq % 3 = 0)
    (hq : 0 ≤ dq) (hk : 0 ≤ dk) : dq = 0 ∧ dk = 5 := by omega

theorem n09_240_admissible :
    3 * (3 : Int) + 1 = 5 * 2 ∧ (3 : Int) % 3 = 0 ∧
    0 < (3 : Int) ∧ 0 < (1 : Int) := by decide

/-- Z45: a 30-digit gain leaves no room for extra seam symbols when k grows by 5. -/
theorem z45_seam_length (J U C w1 w2 : List Nat) (q k : Nat)
    (hU : U.length = 3)
    (hlen : (rooted B34 W9 (w1 ++ J ++ w2) U C q (k + 5)).length =
      (rooted B34 W9 J U C q k).length + 30) :
    w1 = [] ∧ w2 = [] := by
  simp only [rooted_length, List.length_append, hU, Nat.mul_add] at hlen
  have h1 : w1.length = 0 := by omega
  have h2 : w2.length = 0 := by omega
  exact ⟨List.length_eq_zero_iff.mp h1, List.length_eq_zero_iff.mp h2⟩

/-- The same Z45 obstruction with ordinary numeric orbit endpoints. -/
theorem z45_numeric_seam_length (n q k : Nat) (J U C w1 w2 : List Nat)
    (hU : U.length = 3)
    (hsource : pairWord n = rooted B34 W9 J U C q k)
    (htarget : pairWord (orbit 10 n 120) = rooted B34 W9 (w1 ++ J ++ w2) U C q (k + 5))
    (hclock : (digits 10 (orbit 10 n 120)).length = (digits 10 n).length + 30) :
    w1 = [] ∧ w2 = [] := by
  apply z45_seam_length J U C w1 w2 q k hU
  rw [← hsource, ← htarget, pairWord_length, pairWord_length]
  exact hclock

#print axioms n09_numeric_return_gates
#print axioms n09_clocked_numeric_return
#print axioms n09_parameterization
#print axioms n09_first_positive_clock
#print axioms n09_positive_clock_240_unique
#print axioms n09_clock_120_nonnegative_unique
#print axioms z45_seam_length
#print axioms z45_numeric_seam_length

end PaperLength
