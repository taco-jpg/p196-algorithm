import P196.DigitCarry.Flux.MovingCorridorFlux.Core

/-!
Exact temporal accounting for a corridor with independently moving cuts.
Every endpoint below is derived from the local physical column equations;
the final cyclic obstruction does not assume a scalar mass recurrence.
No periodic decimal seed or infinite palindrome-free orbit is constructed.
-/

namespace MovingCorridorFlux

/-- Full one-step boundary contribution: source displacement, the four carry
endpoints, and the mass crossing each output cut. -/
def boundaryFlux (g : Nat) (P A B Q : Nat → Int) (L R L' R' : Nat) : Int :=
  window P R (R + g) - window P L (L + g) +
  A (L + g) - A (R + g) + B R - B L +
  window Q (R + g) R' - window Q (L + g) L'

/-- Internal carry contribution, with its factor `b - 1` omitted. -/
def carryMass (g : Nat) (A B : Nat → Int) (L R : Nat) : Int :=
  window A (L + g + 1) (R + g + 1) + window B L R

/-- Exact scalar accounting derived from the finite column equations. -/
theorem one_step_accounting (b : Int) (g : Nat) (P A B Q : Nat → Int)
    (L R L' R' : Nat) (hLR : L ≤ R) (h : PairColumnOn b g P A B Q L R) :
    window Q L' R' = 2 * window P L R + boundaryFlux g P A B Q L R L' R' -
      (b - 1) * carryMass g A B L R := by
  have he := moving_window_flux_on b g P A B Q L R L' R' hLR h
  rw [window_move P L R (L + g) (R + g)] at he
  unfold boundaryFlux carryMass
  omega

/-- The corresponding modulus law retains every boundary term. -/
theorem one_step_mod (b : Int) (g : Nat) (P A B Q : Nat → Int)
    (L R L' R' : Nat) (hLR : L ≤ R) (h : PairColumnOn b g P A B Q L R) :
    window Q L' R' % (b - 1) =
      (2 * window P L R + boundaryFlux g P A B Q L R L' R') % (b - 1) := by
  rw [one_step_accounting b g P A B Q L R L' R' hLR h, Int.sub_emod]
  simp [Int.mul_emod]

/-- Boundary contributions weighted by successive doublings.  Thus the term
at time `t < n` has weight `2^(n-1-t)`. -/
def weightedFlux (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => 2 * weightedFlux f n + f n

/-- Corridor mass at time `t`. -/
def traceMass (rows : Nat → Nat → Int) (left right : Nat → Nat) (t : Nat) : Int :=
  window (rows t) (left t) (right t)

/-- The actual one-step boundary contribution along a field trace. -/
def traceFlux (rows A B : Nat → Nat → Int) (g left right : Nat → Nat) (t : Nat) : Int :=
  boundaryFlux (g t) (rows t) (A t) (B t) (rows (t + 1))
    (left t) (right t) (left (t + 1)) (right (t + 1))

/-- Internal carry mass along the same field trace. -/
def traceCarry (A B : Nat → Nat → Int) (g left right : Nat → Nat) (t : Nat) : Int :=
  carryMass (g t) (A t) (B t) (left t) (right t)

/-- Exact accounting over an arbitrary number of steps and arbitrary moving
cuts.  The only dynamical hypothesis is the finite physical column equation
on each corridor at each time before `N`. -/
theorem trace_accounting (b : Int) (rows A B : Nat → Nat → Int)
    (g left right : Nat → Nat) (N : Nat)
    (hcuts : ∀ t, t < N → left t ≤ right t)
    (hcolumns : ∀ t, t < N →
      PairColumnOn b (g t) (rows t) (A t) (B t) (rows (t + 1)) (left t) (right t)) :
    traceMass rows left right N =
      (2 : Int)^N * traceMass rows left right 0 +
      weightedFlux (traceFlux rows A B g left right) N -
      (b - 1) * weightedFlux (traceCarry A B g left right) N := by
  induction N with
  | zero => simp [weightedFlux]
  | succ N ih =>
      have hcuts' : ∀ t, t < N → left t ≤ right t := by
        intro t ht
        exact hcuts t (by omega)
      have hcolumns' : ∀ t, t < N →
          PairColumnOn b (g t) (rows t) (A t) (B t) (rows (t + 1)) (left t) (right t) := by
        intro t ht
        exact hcolumns t (by omega)
      have hi := ih hcuts' hcolumns'
      have hs := one_step_accounting b (g N) (rows N) (A N) (B N) (rows (N + 1))
        (left N) (right N) (left (N + 1)) (right (N + 1))
        (hcuts N (by omega)) (hcolumns N (by omega))
      change traceMass rows left right (N + 1) =
        2 * traceMass rows left right N + traceFlux rows A B g left right N -
        (b - 1) * traceCarry A B g left right N at hs
      rw [hs, hi]
      simp only [weightedFlux, Int.pow_succ, Int.mul_add, Int.mul_sub]
      have hp : (2 : Int)^N * 2 * traceMass rows left right 0 =
          2 * ((2 : Int)^N * traceMass rows left right 0) := by
        rw [Int.mul_comm ((2 : Int)^N) 2, Int.mul_assoc]
      rw [hp]
      have hk : (b - 1) * (2 * weightedFlux (traceCarry A B g left right) N) =
          2 * ((b - 1) * weightedFlux (traceCarry A B g left right) N) := by
        rw [← Int.mul_assoc, Int.mul_comm (b - 1) 2, Int.mul_assoc]
      rw [hk]
      omega

/-- A returned corridor imposes a divisibility condition on its weighted
boundary flux.  No recurrence hypothesis is substituted for the local
physical column equations. -/
theorem closed_corridor_flux_dvd (b d : Int) (rows A B : Nat → Nat → Int)
    (g left right : Nat → Nat) (N : Nat)
    (hcuts : ∀ t, t < N → left t ≤ right t)
    (hcolumns : ∀ t, t < N →
      PairColumnOn b (g t) (rows t) (A t) (B t) (rows (t + 1)) (left t) (right t))
    (hreturn : traceMass rows left right N = traceMass rows left right 0)
    (hbase : d ∣ b - 1) (hperiod : d ∣ (2 : Int)^N - 1) :
    d ∣ weightedFlux (traceFlux rows A B g left right) N := by
  have he := trace_accounting b rows A B g left right N hcuts hcolumns
  rw [hreturn] at he
  obtain ⟨k, hk⟩ := hbase
  obtain ⟨j, hj⟩ := hperiod
  refine ⟨k * weightedFlux (traceCarry A B g left right) N -
    j * traceMass rows left right 0, ?_⟩
  rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc, ← hk, ← hj]
  simp only [Int.sub_mul, Int.one_mul] at *
  omega

/-- Base 10, period 76: every physically returned corridor has weighted
boundary flux divisible by 3.  This is a necessary gate-compatibility law. -/
theorem decimal_period76_flux_dvd_three (rows A B : Nat → Nat → Int)
    (g left right : Nat → Nat)
    (hcuts : ∀ t, t < 76 → left t ≤ right t)
    (hcolumns : ∀ t, t < 76 →
      PairColumnOn 10 (g t) (rows t) (A t) (B t) (rows (t + 1)) (left t) (right t))
    (hreturn : traceMass rows left right 76 = traceMass rows left right 0) :
    (3 : Int) ∣ weightedFlux (traceFlux rows A B g left right) 76 := by
  exact closed_corridor_flux_dvd 10 3 rows A B g left right 76 hcuts hcolumns hreturn
    (by decide) (by decide)


/-- Equality of entries on a finite corridor implies equality of its mass. -/
theorem window_congr_on (f q : Nat → Int) (L R : Nat) (hLR : L ≤ R)
    (h : ∀ c, L ≤ c → c < R → f c = q c) : window f L R = window q L R := by
  induction R with
  | zero =>
      have hL : L = 0 := by omega
      subst L
      simp
  | succ R ih =>
      by_cases he : L = R + 1
      · subst L
        simp
      · have hLR' : L ≤ R := by omega
        rw [window_succ_right, window_succ_right]
        rw [ih hLR' (fun c hcL hcR => h c hcL (by omega)), h R hLR' (by omega)]

/-- A literal translated return of the row and both cuts supplies the mass
return premise used by the cyclic theorem. -/
theorem translated_return_mass (rows : Nat → Nat → Int) (left right : Nat → Nat)
    (N D : Nat) (hstart : left 0 ≤ right 0)
    (hleft : left N = left 0 + D) (hright : right N = right 0 + D)
    (hrow : ∀ c, left 0 ≤ c → c < right 0 → rows N (c + D) = rows 0 c) :
    traceMass rows left right N = traceMass rows left right 0 := by
  unfold traceMass
  rw [hleft, hright, ← window_shift (rows N) D (left 0) (right 0)]
  exact window_congr_on _ _ (left 0) (right 0) hstart hrow

/-- Complete finite trace endpoint for a shifted corridor: local column laws
and literal translated return imply weighted boundary-flux compatibility. -/
theorem translated_corridor_flux_dvd (b d : Int) (rows A B : Nat → Nat → Int)
    (g left right : Nat → Nat) (N D : Nat)
    (hstart : left 0 ≤ right 0)
    (hcuts : ∀ t, t < N → left t ≤ right t)
    (hcolumns : ∀ t, t < N →
      PairColumnOn b (g t) (rows t) (A t) (B t) (rows (t + 1)) (left t) (right t))
    (hleft : left N = left 0 + D) (hright : right N = right 0 + D)
    (hrow : ∀ c, left 0 ≤ c → c < right 0 → rows N (c + D) = rows 0 c)
    (hbase : d ∣ b - 1) (hperiod : d ∣ (2 : Int)^N - 1) :
    d ∣ weightedFlux (traceFlux rows A B g left right) N := by
  apply closed_corridor_flux_dvd b d rows A B g left right N hcuts hcolumns
  · exact translated_return_mass rows left right N D hstart hleft hright hrow
  · exact hbase
  · exact hperiod

/-- The concrete period-76 decimal gate condition, with literal shifted-row
return rather than an assumed mass return. -/
theorem decimal_translated_period76_flux_dvd_three (rows A B : Nat → Nat → Int)
    (g left right : Nat → Nat) (D : Nat)
    (hcuts : ∀ t, t < 76 → left t ≤ right t)
    (hcolumns : ∀ t, t < 76 →
      PairColumnOn 10 (g t) (rows t) (A t) (B t) (rows (t + 1)) (left t) (right t))
    (hleft : left 76 = left 0 + D) (hright : right 76 = right 0 + D)
    (hrow : ∀ c, left 0 ≤ c → c < right 0 → rows 76 (c + D) = rows 0 c) :
    (3 : Int) ∣ weightedFlux (traceFlux rows A B g left right) 76 := by
  exact translated_corridor_flux_dvd 10 3 rows A B g left right 76 D
    (hcuts 0 (by decide)) hcuts hcolumns hleft hright hrow (by decide) (by decide)

end MovingCorridorFlux

#print axioms MovingCorridorFlux.one_step_accounting
#print axioms MovingCorridorFlux.one_step_mod
#print axioms MovingCorridorFlux.trace_accounting
#print axioms MovingCorridorFlux.closed_corridor_flux_dvd
#print axioms MovingCorridorFlux.decimal_period76_flux_dvd_three

#print axioms MovingCorridorFlux.translated_return_mass
#print axioms MovingCorridorFlux.translated_corridor_flux_dvd
#print axioms MovingCorridorFlux.decimal_translated_period76_flux_dvd_three
