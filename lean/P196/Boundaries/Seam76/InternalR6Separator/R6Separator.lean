import P196.Bands.Absorbing.Absorb
import P196.Boundaries.Seam76.AssemblyMod11.Data

/-! A fixed constructive ansatz for the original N76 seam. This file only
checks the proposed separator's literal normalization and homogeneous bulk
orbit. It asserts no accepted seam, edge, cycle, or decimal witness. The
general absorption theorem is imported unchanged. -/
namespace N76Construction.R6Separator

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11

def coefficient (t : Nat) : Nat := if t % 2 = 0 then 6 else 12
def separator (t : Nat) : List Nat := List.replicate 2 (coefficient t)

def Shape (Q : Nat → List Nat) : Prop :=
  ∀ t, t < 76 → (Q t).length = 18 ∧
    (Q t).getD 8 0 = coefficient t ∧ (Q t).getD 9 0 = coefficient t

theorem coefficient_bounded (t : Nat) : coefficient t ≤ 18 := by
  unfold coefficient
  split <;> omega

theorem coefficient_nonneutral (t : Nat) : coefficient t ≠ 9 := by
  unfold coefficient
  split <;> omega

/-- The first digit still depends on its actual incoming bit. Only the
outgoing carry is reset by the nonneutral separator. -/
theorem actual_normalization (t e : Nat) (he : e ≤ 1) :
    norm 10 (separator t) e =
      ([(coefficient t + e) % 10, AbsorbingBand.ya 10 (coefficient t)],
        AbsorbingBand.kc 10 (coefficient t)) := by
  simpa only [separator, List.replicate_succ, List.replicate_zero] using
    AbsorbingBand.norm_replicate_absorb (b := 10) (c := coefficient t)
      (by decide) (coefficient_bounded t) (coefficient_nonneutral t) he 1

theorem actual_exit (t e : Nat) (he : e ≤ 1) :
    (norm 10 (separator t) e).2 = t % 2 := by
  rw [actual_normalization t e he]
  have ht : t % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : t % 2 = 0
  · simp only [coefficient, h, if_pos, AbsorbingBand.kc]
    decide
  · have h1 : t % 2 = 1 := by omega
    simp only [coefficient, h1, show ¬ (1 = 0) by decide, if_false,
      AbsorbingBand.kc]
    decide

/-- This homogeneous bulk identity is used only to motivate the fixed
separator constraint. Boundary acceptance remains an original edge check. -/
theorem homogeneous_cycle (t : Nat) :
    let D := (norm 10 (separator t) (AbsorbingBand.kc 10 (coefficient t))).1
    List.zipWith (· + ·) D (rotL D (growth t)).reverse = separator (t + 1) := by
  have ht : t % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h : t % 2 = 0
  · have hn : (t + 1) % 2 = 1 := by omega
    simp [separator, coefficient, h, hn, AbsorbingBand.kc, growth,
      norm_cons, norm_nil, rotL]
  · have h1 : t % 2 = 1 := by omega
    have hn : (t + 1) % 2 = 0 := by omega
    simp [separator, coefficient, h1, hn, AbsorbingBand.kc, growth,
      norm_cons, norm_nil, rotL]

#print axioms coefficient_bounded
#print axioms coefficient_nonneutral
#print axioms actual_normalization
#print axioms actual_exit
#print axioms homogeneous_cycle

end N76Construction.R6Separator
