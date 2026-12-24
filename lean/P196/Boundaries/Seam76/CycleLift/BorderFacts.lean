import P196.Boundaries.Seam76.CycleLift.BorderBlock00
import P196.Boundaries.Seam76.CycleLift.BorderBlock01
import P196.Boundaries.Seam76.CycleLift.BorderBlock02
import P196.Boundaries.Seam76.CycleLift.BorderBlock03
import P196.Boundaries.Seam76.CycleLift.BorderBlock04
import P196.Boundaries.Seam76.CycleLift.BorderBlock05
import P196.Boundaries.Seam76.CycleLift.BorderBlock06
import P196.Boundaries.Seam76.CycleLift.BorderBlock07
import P196.Boundaries.Seam76.CycleLift.BorderBlock08
import P196.Boundaries.Seam76.CycleLift.BorderBlock09
import P196.Boundaries.Seam76.CycleLift.BorderBlock10
import P196.Boundaries.Seam76.CycleLift.BorderBlock11
import P196.Boundaries.Seam76.CycleLift.BorderBlock12
import P196.Boundaries.Seam76.CycleLift.BorderBlock13
import P196.Boundaries.Seam76.CycleLift.BorderBlock14
import P196.Boundaries.Seam76.CycleLift.BorderBlock15
import P196.Boundaries.Seam76.CycleLift.BorderBlock16
import P196.Boundaries.Seam76.CycleLift.BorderBlock17
import P196.Boundaries.Seam76.CycleLift.BorderBlock18

/-! Fixed-border geometry and exact +76 identities for the literal N76 data.
These statements contain no unknown-Q enumeration or edge-acceptance premise. -/
namespace N76CycleLift

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

structure BorderGeometry (t : Nat) : Prop where
  outer_length : (pieces t).U.length = 20
  inner_length : (pieces t).V.length = 3
  left_bounded : ∀ v ∈ (pieces t).left, v ≤ 18
  right_bounded : ∀ v ∈ (pieces t).right, v ≤ 18
  before_le_target : beforeLength t ≤ (targetBefore t).length
  seamMove_le_one : seamMove t ≤ 1
  length_balance : (targetBefore t).length + (targetAfter t).length =
    beforeLength t + (pieces t).right.length + 3

private theorem geometry_checked : ∀ t : Fin 456, BorderChecks.geometry t.val := by
  intro t
  have ht := t.isLt
  have hq : t.val / 24 = 0 ∨ t.val / 24 = 1 ∨ t.val / 24 = 2 ∨ t.val / 24 = 3 ∨ t.val / 24 = 4 ∨ t.val / 24 = 5 ∨ t.val / 24 = 6 ∨ t.val / 24 = 7 ∨ t.val / 24 = 8 ∨ t.val / 24 = 9 ∨ t.val / 24 = 10 ∨ t.val / 24 = 11 ∨ t.val / 24 = 12 ∨ t.val / 24 = 13 ∨ t.val / 24 = 14 ∨ t.val / 24 = 15 ∨ t.val / 24 = 16 ∨ t.val / 24 = 17 ∨ t.val / 24 = 18 := by omega
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have heq : 0 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry00 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)
  · have heq : 24 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry01 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)
  · have heq : 48 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry02 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)
  · have heq : 72 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry03 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)
  · have heq : 96 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry04 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)
  · have heq : 120 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry05 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)
  · have heq : 144 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry06 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)
  · have heq : 168 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry07 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)
  · have heq : 192 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry08 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)
  · have heq : 216 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry09 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)
  · have heq : 240 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry10 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)
  · have heq : 264 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry11 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)
  · have heq : 288 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry12 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)
  · have heq : 312 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry13 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)
  · have heq : 336 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry14 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)
  · have heq : 360 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry15 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)
  · have heq : 384 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry16 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)
  · have heq : 408 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry17 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)
  · have heq : 432 + t.val % 24 = t.val := by omega
    simpa only [heq] using (BorderChecks.geometry18 ⟨t.val % 24, Nat.mod_lt _ (by decide)⟩)

theorem border_geometry (t : Nat) (ht : t < 456) : BorderGeometry t := by
  have h := geometry_checked ⟨t, ht⟩
  unfold BorderChecks.geometry at h
  obtain ⟨hu, hv, hl, hr, hb, hm, hbal⟩ := h
  refine ⟨hu, hv, ?_, ?_, hb, hm, hbal⟩
  · intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp hl v hv)
  · intro v hv
    exact of_decide_eq_true (List.all_eq_true.mp hr v hv)

/-- The subtraction defining the seam move is exact, with no truncated part. -/
theorem before_add_seamMove (t : Nat) (ht : t < 456) :
    beforeLength t + seamMove t = (targetBefore t).length := by
  have h := (border_geometry t ht).before_le_target
  unfold seamMove
  omega

private theorem shift_checked : ∀ t : Fin 380, ∀ e : Fin 2, BorderChecks.shift t.val e.val := by
  intro t e
  have ht := t.isLt
  have hq : t.val / 20 = 0 ∨ t.val / 20 = 1 ∨ t.val / 20 = 2 ∨ t.val / 20 = 3 ∨ t.val / 20 = 4 ∨ t.val / 20 = 5 ∨ t.val / 20 = 6 ∨ t.val / 20 = 7 ∨ t.val / 20 = 8 ∨ t.val / 20 = 9 ∨ t.val / 20 = 10 ∨ t.val / 20 = 11 ∨ t.val / 20 = 12 ∨ t.val / 20 = 13 ∨ t.val / 20 = 14 ∨ t.val / 20 = 15 ∨ t.val / 20 = 16 ∨ t.val / 20 = 17 ∨ t.val / 20 = 18 := by omega
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have heq : 0 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift00 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)
  · have heq : 20 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift01 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)
  · have heq : 40 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift02 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)
  · have heq : 60 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift03 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)
  · have heq : 80 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift04 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)
  · have heq : 100 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift05 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)
  · have heq : 120 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift06 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)
  · have heq : 140 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift07 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)
  · have heq : 160 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift08 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)
  · have heq : 180 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift09 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)
  · have heq : 200 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift10 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)
  · have heq : 220 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift11 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)
  · have heq : 240 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift12 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)
  · have heq : 260 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift13 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)
  · have heq : 280 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift14 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)
  · have heq : 300 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift15 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)
  · have heq : 320 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift16 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)
  · have heq : 340 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift17 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)
  · have heq : 360 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.shift18 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩ e)

private theorem target_checked : ∀ t : Fin 380, BorderChecks.target t.val := by
  intro t
  have ht := t.isLt
  have hq : t.val / 20 = 0 ∨ t.val / 20 = 1 ∨ t.val / 20 = 2 ∨ t.val / 20 = 3 ∨ t.val / 20 = 4 ∨ t.val / 20 = 5 ∨ t.val / 20 = 6 ∨ t.val / 20 = 7 ∨ t.val / 20 = 8 ∨ t.val / 20 = 9 ∨ t.val / 20 = 10 ∨ t.val / 20 = 11 ∨ t.val / 20 = 12 ∨ t.val / 20 = 13 ∨ t.val / 20 = 14 ∨ t.val / 20 = 15 ∨ t.val / 20 = 16 ∨ t.val / 20 = 17 ∨ t.val / 20 = 18 := by omega
  rcases hq with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have heq : 0 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target00 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)
  · have heq : 20 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target01 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)
  · have heq : 40 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target02 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)
  · have heq : 60 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target03 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)
  · have heq : 80 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target04 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)
  · have heq : 100 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target05 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)
  · have heq : 120 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target06 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)
  · have heq : 140 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target07 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)
  · have heq : 160 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target08 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)
  · have heq : 180 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target09 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)
  · have heq : 200 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target10 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)
  · have heq : 220 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target11 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)
  · have heq : 240 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target12 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)
  · have heq : 260 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target13 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)
  · have heq : 280 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target14 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)
  · have heq : 300 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target15 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)
  · have heq : 320 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target16 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)
  · have heq : 340 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target17 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)
  · have heq : 360 + t.val % 20 = t.val := by omega
    simpa only [heq] using (BorderChecks.target18 ⟨t.val % 20, Nat.mod_lt _ (by decide)⟩)

theorem lowHead_shift76 (t lo : Nat) (ht : t < 380) (hlo : lo ≤ 1) :
    lowHead (t + 76) lo = lowHead t lo := by
  exact (shift_checked ⟨t, ht⟩ ⟨lo, by omega⟩).1

theorem highLeft_shift76 (t hi : Nat) (ht : t < 380) (hhi : hi ≤ 1) :
    highLeft (t + 76) hi = highLeft t hi := by
  exact (shift_checked ⟨t, ht⟩ ⟨hi, by omega⟩).2.1

theorem highRight_shift76 (t lo : Nat) (ht : t < 380) (hlo : lo ≤ 1) :
    highRight (t + 76) lo = highRight t lo := by
  exact (shift_checked ⟨t, ht⟩ ⟨lo, by omega⟩).2.2.1

theorem targetLeft_shift76 (t : Nat) (ht : t < 380) :
    targetLeft (t + 76) = targetLeft t := by
  exact (target_checked ⟨t, ht⟩).1

theorem targetRight_shift76 (t : Nat) (ht : t < 380) :
    targetRight (t + 76) = targetRight t := by
  exact (target_checked ⟨t, ht⟩).2

theorem prefixMatches_shift76 (t hi : Nat) (ht : t < 380) (hhi : hi ≤ 1) :
    prefixMatches (t + 76) hi ↔ prefixMatches t hi := by
  exact (shift_checked ⟨t, ht⟩ ⟨hi, by omega⟩).2.2.2.1

theorem suffixMatches_shift76 (t lo : Nat) (ht : t < 380) (hlo : lo ≤ 1) :
    suffixMatches (t + 76) lo ↔ suffixMatches t lo := by
  exact (shift_checked ⟨t, ht⟩ ⟨lo, by omega⟩).2.2.2.2

#print axioms border_geometry
#print axioms before_add_seamMove
#print axioms lowHead_shift76
#print axioms highLeft_shift76
#print axioms highRight_shift76
#print axioms targetLeft_shift76
#print axioms targetRight_shift76
#print axioms prefixMatches_shift76
#print axioms suffixMatches_shift76

end N76CycleLift
