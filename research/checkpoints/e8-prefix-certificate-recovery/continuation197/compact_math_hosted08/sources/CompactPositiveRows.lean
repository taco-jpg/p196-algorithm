import CompactCheck

/-! Bounded symmetric rows after any positive original Compact step.
The bound on the appended digit comes from the original donor record. -/
namespace Rec0Rotation.CompactPositiveRows
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem tail_member (D : List Nat) (a : Nat) (ha : a ∈ D.tail) :
    a ∈ D := by
  cases D with
  | nil => exact ha
  | cons d T => exact List.mem_cons_of_mem d ha

private theorem step_rows_of_delay (t : Nat) (p : W20Spatial.Port)
    (C : List Nat) (hp : p.delay ≤ 9) :
    Bounded (compactStep t p C) ∧
      (compactStep t p C).reverse = compactStep t p C := by
  let D := (norm 10 C p.lo).1
  let E := if t%4=0 then D.tail else if t%2=0 then D++[p.delay] else D
  have hD : ∀ a ∈ D, a < 10 := norm_digit_lt 10 (by decide) C p.lo
  have hE : ∀ a ∈ E, a < 10 := by
    intro a ha
    dsimp only [E] at ha
    by_cases h4 : t%4=0
    · rw [if_pos h4] at ha
      exact hD a (tail_member D a ha)
    · rw [if_neg h4] at ha
      by_cases h2 : t%2=0
      · rw [if_pos h2] at ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hD a ha
        · have he : a = p.delay := by simpa only [List.mem_singleton] using ha
          omega
      · rw [if_neg h2] at ha
        exact hD a ha
  change Bounded (pairs E) ∧ (pairs E).reverse = pairs E
  exact ⟨MovingWall.NineWire.pairs_bound E hE, pairs_reverse E⟩

private theorem original_delay_bound (u t : Nat) :
    (donorPort u t).delay ≤ 9 := by
  have hb : Bounded periodicDonor := by
    unfold periodicDonor
    exact frame_bounded 4 (by intro a ha; cases ha)
  have hr : Bounded (run periodicDonor (t%8)) :=
    (run_aligned hb (t%8) (by omega)).2.1
  have hv := record_valid t (t%8) (place (t/8+1) (t%8)+u) rfl hr
  simpa only [donorPort] using hv.2.2.1

/-- Every positive-time original compact core is bounded and symmetric.
No bound on the initial coefficients, cut restriction, or compatibility flag
is needed for this row invariant. -/
theorem compactRun_positive_rows (u : Nat) (C : List Nat) (t : Nat) :
    Bounded (compactRun u C (t+1)).1 ∧
      ((compactRun u C (t+1)).1).reverse = (compactRun u C (t+1)).1 := by
  change Bounded (compactStep t (donorPort u t) (compactRun u C t).1) ∧
    (compactStep t (donorPort u t) (compactRun u C t).1).reverse =
      compactStep t (donorPort u t) (compactRun u C t).1
  exact step_rows_of_delay t (donorPort u t) (compactRun u C t).1
    (original_delay_bound u t)

#print axioms compactRun_positive_rows
end Rec0Rotation.CompactPositiveRows
