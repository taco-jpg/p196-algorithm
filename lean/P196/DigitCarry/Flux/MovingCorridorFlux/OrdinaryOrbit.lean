import P196.DigitCarry.Flux.MovingCorridorFlux.Physical
import P196.DigitCarry.Flux.MovingCorridorFlux.Cyclic
import P196.Bands.MovingWall.NineWireCore

/-!
# Moving-corridor flux on an actual ordinary reverse-and-add orbit

Every row and carry field is defined from the canonical digits of
`Agent120.Neutral.orbit`.  The final translated-return theorem assumes no
independent carry fields or column-law axioms.  It is a necessary condition
for a finite returned corridor, not a construction of a returned corridor.
-/

namespace MovingCorridorFlux

open Agent120.Neutral

/-- Canonical digit row at an actual time of ordinary reverse-and-add. -/
def orbitDigits (b seed t : Nat) : List Nat := digits b (orbit b seed t)

/-- Actual symmetric digit-pair coefficients. -/
def orbitPairs (b seed t : Nat) : List Nat := pairs (orbitDigits b seed t)

def orbitRows (b seed t : Nat) : Nat → Int := coeffField (orbitPairs b seed t)

def orbitLow (b seed t : Nat) : Nat → Int := lowCarryField b (orbitPairs b seed t)

def orbitHigh (b seed t : Nat) : Nat → Int := highCarryField b (orbitPairs b seed t)

def orbitOverflow (b seed t : Nat) : Nat := (norm b (orbitPairs b seed t) 0).2

/-- Boundary flux computed solely from the actual ordinary orbit and cuts. -/
def orbitBoundaryFlux (b seed : Nat) (left right : Nat → Nat) : Nat → Int :=
  traceFlux (orbitRows b seed) (orbitLow b seed) (orbitHigh b seed)
    (orbitOverflow b seed) left right

private theorem orbit_positive (b seed : Nat) (hseed : 0 < seed) :
    ∀ t, 0 < orbit b seed t
  | 0 => hseed
  | t + 1 => by
      have ih := orbit_positive b seed hseed t
      change 0 < orbit b seed t + revNat b (orbit b seed t)
      omega

private theorem orbit_digits_nonempty (b seed : Nat) (hb : 2 ≤ b) (hseed : 0 < seed)
    (t : Nat) : orbitDigits b seed t ≠ [] := by
  intro he
  have hv := val_digits b hb (orbit b seed t)
  change val b (orbitDigits b seed t) = orbit b seed t at hv
  rw [he, val_nil] at hv
  have hp := orbit_positive b seed hseed t
  omega

/-- The finite local equation is a theorem of the actual ordinary orbit. -/
theorem ordinary_orbit_columns (b seed : Nat) (hb : 2 ≤ b) (hseed : 0 < seed)
    (t L R : Nat) (hwidth : R + orbitOverflow b seed t ≤ (orbitDigits b seed t).length) :
    PairColumnOn (b : Int) (orbitOverflow b seed t)
      (orbitRows b seed t) (orbitLow b seed t) (orbitHigh b seed t)
      (orbitRows b seed (t + 1)) L R := by
  have hcan : Canonical b (orbitDigits b seed t) :=
    MovingWall.NineWire.digits_canonical b hb (orbit b seed t)
  have he := ordinary_pair_columns b hb (orbitDigits b seed t)
    (orbit_digits_nonempty b seed hb hseed t) hcan L R hwidth
  have hv : val b (orbitDigits b seed t) = orbit b seed t :=
    val_digits b hb (orbit b seed t)
  rw [hv] at he
  exact he

/-- Exact temporal accounting with all fields obtained from ordinary digits. -/
theorem ordinary_orbit_accounting (b seed : Nat) (hb : 2 ≤ b) (hseed : 0 < seed)
    (left right : Nat → Nat) (period : Nat)
    (hcuts : ∀ t, t < period → left t ≤ right t)
    (hwidth : ∀ t, t < period →
      right t + orbitOverflow b seed t ≤ (orbitDigits b seed t).length) :
    traceMass (orbitRows b seed) left right period =
      (2 : Int)^period * traceMass (orbitRows b seed) left right 0 +
      weightedFlux (orbitBoundaryFlux b seed left right) period -
      ((b : Int) - 1) * weightedFlux
        (traceCarry (orbitLow b seed) (orbitHigh b seed) (orbitOverflow b seed) left right) period := by
  apply trace_accounting (b : Int) (orbitRows b seed) (orbitLow b seed)
    (orbitHigh b seed) (orbitOverflow b seed) left right period hcuts
  intro t ht
  exact ordinary_orbit_columns b seed hb hseed t (left t) (right t) (hwidth t ht)

/-- A literal translated return in the actual ordinary orbit has compatible
weighted boundary flux.  There is no arbitrary column-law or carry premise.
The width hypothesis covers both endpoint cuts, and reserves the overflow
column exactly at the times where a transition is used. -/
theorem ordinary_orbit_translated_flux_dvd (b seed : Nat) (hb : 2 ≤ b) (hseed : 0 < seed)
    (d : Int) (left right : Nat → Nat) (period shift : Nat)
    (hcuts : ∀ t, t ≤ period → left t ≤ right t)
    (hwidth : ∀ t, t ≤ period →
      right t + (if t < period then orbitOverflow b seed t else 0) ≤ (orbitDigits b seed t).length)
    (hleft : left period = left 0 + shift)
    (hright : right period = right 0 + shift)
    (hrow : ∀ c, left 0 ≤ c → c < right 0 →
      orbitRows b seed period (c + shift) = orbitRows b seed 0 c)
    (hbase : d ∣ (b : Int) - 1) (hperiod : d ∣ (2 : Int)^period - 1) :
    d ∣ weightedFlux (orbitBoundaryFlux b seed left right) period := by
  apply translated_corridor_flux_dvd (b : Int) d (orbitRows b seed) (orbitLow b seed)
    (orbitHigh b seed) (orbitOverflow b seed) left right period shift
    (hcuts 0 (Nat.zero_le _))
  · intro t ht
    exact hcuts t (by omega)
  · intro t ht
    apply ordinary_orbit_columns b seed hb hseed t (left t) (right t)
    simpa only [if_pos ht] using hwidth t (by omega)
  · exact hleft
  · exact hright
  · exact hrow
  · exact hbase
  · exact hperiod

/-- Period-76 decimal specialization on an actual positive ordinary orbit. -/
theorem ordinary_decimal_period76_flux_dvd_three (seed : Nat) (hseed : 0 < seed)
    (left right : Nat → Nat) (shift : Nat)
    (hcuts : ∀ t, t ≤ 76 → left t ≤ right t)
    (hwidth : ∀ t, t ≤ 76 →
      right t + (if t < 76 then orbitOverflow 10 seed t else 0) ≤ (orbitDigits 10 seed t).length)
    (hleft : left 76 = left 0 + shift) (hright : right 76 = right 0 + shift)
    (hrow : ∀ c, left 0 ≤ c → c < right 0 →
      orbitRows 10 seed 76 (c + shift) = orbitRows 10 seed 0 c) :
    (3 : Int) ∣ weightedFlux (orbitBoundaryFlux 10 seed left right) 76 := by
  exact ordinary_orbit_translated_flux_dvd 10 seed (by decide) hseed 3 left right
    76 shift hcuts hwidth hleft hright hrow (by decide) (by decide)

end MovingCorridorFlux

#print axioms MovingCorridorFlux.ordinary_orbit_columns
#print axioms MovingCorridorFlux.ordinary_orbit_accounting
#print axioms MovingCorridorFlux.ordinary_orbit_translated_flux_dvd
#print axioms MovingCorridorFlux.ordinary_decimal_period76_flux_dvd_three
