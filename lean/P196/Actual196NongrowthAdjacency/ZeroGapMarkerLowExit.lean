import P196.Foundations.LychrelDigitSums

/-!
Scalar exit classification for the stipulated emission ports
(1,0), (0,1), (0,1).

The auxiliary values a, b, c are independently bounded carry bits.
Connecting these scalar constraints to an actual finite-word path
is a separate proof obligation.
-/

namespace P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def LowMarkerExit (x : Nat) : Prop :=
  x ≤ 8 ∧
    ∃ a b c : Nat,
      a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧
        let y := 2 * x + 1 + a
        let z := y % 10 + (y + b) % 10
        (y + b) / 10 = 1 ∧
          (z + c) / 10 = 1 ∧
          z % 10 + (z + c) % 10 ≤ 9

/-- Exact scalar exit set for the stipulated three emission ports. -/
theorem low_marker_exit_iff (x : Nat) :
    LowMarkerExit x ↔ x = 4 ∨ x = 6 ∨ x = 7 ∨ x = 8 := by
  unfold LowMarkerExit
  constructor
  · rintro ⟨hx, a, b, c, ha, hb, hc, hports⟩
    dsimp only at hports
    rcases hports with ⟨hy, hz, hout⟩
    omega
  · intro hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨by decide, 0, 1, 1,
        by decide, by decide, by decide, ?_⟩
      decide
    · refine ⟨by decide, 1, 1, 1,
        by decide, by decide, by decide, ?_⟩
      decide
    · refine ⟨by decide, 0, 0, 0,
        by decide, by decide, by decide, ?_⟩
      decide
    · refine ⟨by decide, 0, 0, 0,
        by decide, by decide, by decide, ?_⟩
      decide

#print axioms low_marker_exit_iff

end P196.Actual196NongrowthAdjacency.ZeroGapMarkerLowExit
