import Std

/-!
Exact carry accounting on a finite corridor.  All entries are integers, so
oriented windows support independently moving left and right cuts.  The
hypothesis is the local two-pass column equation; no global orbit, safety,
or recurrent decimal seed is asserted by this module.
-/

namespace MovingCorridorFlux

/-- Unweighted sum over indices strictly below `n`. -/
def prefixSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => prefixSum f n + f n

/-- Oriented half-open window.  For `L ≤ R` this is the usual finite sum;
for reversed cuts it is its negative. -/
def window (f : Nat → Int) (L R : Nat) : Int :=
  prefixSum f R - prefixSum f L

@[simp] theorem prefixSum_zero (f : Nat → Int) : prefixSum f 0 = 0 := rfl

@[simp] theorem prefixSum_succ (f : Nat → Int) (n : Nat) :
    prefixSum f (n + 1) = prefixSum f n + f n := rfl

@[simp] theorem window_self (f : Nat → Int) (L : Nat) : window f L L = 0 := by
  simp [window]

theorem window_succ_right (f : Nat → Int) (L R : Nat) :
    window f L (R + 1) = window f L R + f R := by
  simp only [window, prefixSum_succ]
  omega

theorem window_concat (f : Nat → Int) (L M R : Nat) :
    window f L M + window f M R = window f L R := by
  unfold window
  omega

theorem window_move (f : Nat → Int) (L R L' R' : Nat) :
    window f L' R' = window f L R + window f R R' - window f L L' := by
  unfold window
  omega

theorem prefixSum_shift (f : Nat → Int) (g n : Nat) :
    prefixSum (fun c => f (c + g)) n = window f g (n + g) := by
  induction n with
  | zero => simp [window]
  | succ n ih =>
      simp only [prefixSum_succ, ih, window]
      have he : n + 1 + g = (n + g) + 1 := by omega
      rw [he, prefixSum_succ]
      omega

theorem window_shift (f : Nat → Int) (g L R : Nat) :
    window (fun c => f (c + g)) L R = window f (L + g) (R + g) := by
  unfold window
  rw [prefixSum_shift, prefixSum_shift]
  unfold window
  omega

/-- The two carries are ordered in opposite directions.  Overflow displacement
`g` changes which high-side output is paired with a low-side column. -/
def PairColumn (b : Int) (g : Nat) (P A B Q : Nat → Int) : Prop :=
  ∀ c, Q (c + g) = P (c + g) + P c + A (c + g) - b * A (c + g + 1) +
    B (c + 1) - b * B c

/-- Local column equations only on the finite source interval. -/
def PairColumnOn (b : Int) (g : Nat) (P A B Q : Nat → Int) (L R : Nat) : Prop :=
  ∀ c, L ≤ c → c < R →
    Q (c + g) = P (c + g) + P c + A (c + g) - b * A (c + g + 1) +
      B (c + 1) - b * B c

/-- Exact telescoping before taking a residue. -/
theorem pair_prefix_flux (b : Int) (g : Nat) (P A B Q : Nat → Int)
    (h : PairColumn b g P A B Q) (n : Nat) :
    prefixSum (fun c => Q (c + g)) n =
      prefixSum (fun c => P (c + g)) n + prefixSum P n +
      A g - A (n + g) + B n - B 0 -
      (b - 1) * (prefixSum (fun c => A (c + g + 1)) n + prefixSum B n) := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
      simp only [prefixSum_succ]
      rw [ih, h n]
      have he : n + 1 + g = n + g + 1 := by omega
      rw [he]
      simp only [Int.mul_add, Int.sub_mul, Int.one_mul]
      omega

/-- Both sides of the fixed-window formula include every internal carry;
its coefficient `b - 1` is what disappears modulo `b - 1`. -/
theorem fixed_window_flux (b : Int) (g : Nat) (P A B Q : Nat → Int)
    (h : PairColumn b g P A B Q) (L R : Nat) :
    window Q (L + g) (R + g) =
      window P (L + g) (R + g) + window P L R +
      A (L + g) - A (R + g) + B R - B L -
      (b - 1) * (window A (L + g + 1) (R + g + 1) + window B L R) := by
  have hR := pair_prefix_flux b g P A B Q h R
  have hL := pair_prefix_flux b g P A B Q h L
  rw [prefixSum_shift, prefixSum_shift] at hR hL
  have hAR : prefixSum (fun c => A (c + g + 1)) R = window A (g + 1) (R + g + 1) := by
    simpa only [Nat.add_assoc] using prefixSum_shift A (g + 1) R
  have hAL : prefixSum (fun c => A (c + g + 1)) L = window A (g + 1) (L + g + 1) := by
    simpa only [Nat.add_assoc] using prefixSum_shift A (g + 1) L
  rw [hAR] at hR
  rw [hAL] at hL
  unfold window at *
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.one_mul] at *
  omega

/-- Independently moving cuts add the exact right-entering mass and subtract
exactly the left-leaving mass.  Oriented windows also cover cuts moving left. -/
theorem moving_window_flux (b : Int) (g : Nat) (P A B Q : Nat → Int)
    (h : PairColumn b g P A B Q) (L R L' R' : Nat) :
    window Q L' R' =
      window P (L + g) (R + g) + window P L R +
      A (L + g) - A (R + g) + B R - B L -
      (b - 1) * (window A (L + g + 1) (R + g + 1) + window B L R) +
      window Q (R + g) R' - window Q (L + g) L' := by
  rw [window_move Q (L + g) (R + g) L' R', fixed_window_flux b g P A B Q h]


/-- Finite-row version: no column equation is needed outside `[L,R)`. -/
theorem fixed_window_flux_on (b : Int) (g : Nat) (P A B Q : Nat → Int)
    (L R : Nat) (hLR : L ≤ R) (h : PairColumnOn b g P A B Q L R) :
    window Q (L + g) (R + g) =
      window P (L + g) (R + g) + window P L R +
      A (L + g) - A (R + g) + B R - B L -
      (b - 1) * (window A (L + g + 1) (R + g + 1) + window B L R) := by
  induction R with
  | zero =>
      have hL : L = 0 := by omega
      subst L
      simp [window]
  | succ R ih =>
      by_cases he : L = R + 1
      · subst L
        simp [window]
      · have hLR' : L ≤ R := by omega
        have hi := ih hLR' (fun c hcL hcR => h c hcL (by omega))
        have hc := h R hLR' (by omega)
        have he1 : R + 1 + g = (R + g) + 1 := by omega
        rw [he1]
        rw [window_succ_right Q, window_succ_right P,
          window_succ_right P, window_succ_right A, window_succ_right B]
        rw [hi, hc]
        simp only [Int.mul_add, Int.sub_mul, Int.one_mul]
        omega

/-- Exact flux for arbitrary independently moving cuts, using only the local
physical equations on the old finite corridor. -/
theorem moving_window_flux_on (b : Int) (g : Nat) (P A B Q : Nat → Int)
    (L R L' R' : Nat) (hLR : L ≤ R) (h : PairColumnOn b g P A B Q L R) :
    window Q L' R' =
      window P (L + g) (R + g) + window P L R +
      A (L + g) - A (R + g) + B R - B L -
      (b - 1) * (window A (L + g + 1) (R + g + 1) + window B L R) +
      window Q (R + g) R' - window Q (L + g) L' := by
  rw [window_move Q (L + g) (R + g) L' R', fixed_window_flux_on b g P A B Q L R hLR h]

/-- The exact entering/leaving correction is retained after internal carries
vanish modulo `b - 1`.  Decimal specialization uses modulus 9. -/
theorem moving_window_mod_on (b : Int) (g : Nat) (P A B Q : Nat → Int)
    (L R L' R' : Nat) (hLR : L ≤ R) (h : PairColumnOn b g P A B Q L R) :
    window Q L' R' % (b - 1) =
      (window P (L + g) (R + g) + window P L R +
       A (L + g) - A (R + g) + B R - B L +
       window Q (R + g) R' - window Q (L + g) L') % (b - 1) := by
  have he := moving_window_flux_on b g P A B Q L R L' R' hLR h
  have he' : window Q L' R' =
      (window P (L + g) (R + g) + window P L R +
       A (L + g) - A (R + g) + B R - B L +
       window Q (R + g) R' - window Q (L + g) L') -
      (b - 1) * (window A (L + g + 1) (R + g + 1) + window B L R) := by omega
  rw [he', Int.sub_emod]
  simp [Int.mul_emod]

end MovingCorridorFlux

#print axioms MovingCorridorFlux.fixed_window_flux
#print axioms MovingCorridorFlux.moving_window_flux

#print axioms MovingCorridorFlux.fixed_window_flux_on
#print axioms MovingCorridorFlux.moving_window_flux_on
#print axioms MovingCorridorFlux.moving_window_mod_on
