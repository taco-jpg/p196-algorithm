import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceEntranceLift
import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthNineStrip
import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightNineCentreExit
import P196.Actual196NongrowthAdjacency.ZeroGapSevenEightGrowthCentreModNine

/-!
The odd emitted centre in the seven/eight family forces a complete-value
residue in the SAME source history. This partial checkpoint contains
the normalization transport and local geometry used by the public consumers.
-/
namespace P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre

open DecimalDigits FoldedDecimal
open ZeroGapFourMarkerNextSevenEight ZeroGapSevenEightNextNine
open ZeroGapSevenEightNineStrip ZeroGapSevenEightSourceEntranceLift
open ZeroGapSevenEightGrowthNineStrip

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private theorem next_value_mod_nine
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    value (nextColumns q L) (nextWidth q L) % 9 = (2*value q L)%9 := by
  obtain ⟨n, d, _, hcan, hrep⟩ :=
    valid_word_realizable q L ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2
  obtain ⟨d1, hcan1, hrep1⟩ := representation_next n d q L hcan hrep
  have hstep0 := step_eq_word_value n d q L hcan hrep
  have hstep1 := step_eq_word_value (Lychrel196.step n) d1
    (nextColumns q L) (nextWidth q L) hcan1 hrep1
  have hmod := Lychrel196.step_mod9 (Lychrel196.step n)
  rw [hstep1, hstep0] at hmod
  exact hmod

private theorem residue_three_halves_six (Q G : Nat)
    (hG : G%9 = 3) (hnext : G%9 = (2*Q)%9) : Q%9 = 6 := by
  omega

private theorem entrance_seed_shape
    (F A B G V p t r D R : Nat)
    (hs : SourceEntranceSupport F A B G V p t r D R) :
    G = F+4 := by
  rcases hs.2.2 with hseven | height
  · simpa only [hseven.1] using hseven.2.2.2.1
  · simpa only [height.1] using height.2.2.2.1

private theorem seed_residue_cases (F : Nat) (hF : F = 7 ∨ F = 8) :
    F-5 = 2 ∨ F-5 = 3 := by
  omega

private theorem seed_residue_value (F G : Nat)
    (hF : F = 7 ∨ F = 8) (hG : G = F+4) :
    G = (F-5)+9 := by
  omega

private theorem source_prefix_geometry (L j : Nat)
    (hj0 : 6 ≤ j) (hj : j < L-4) : 4 ≤ j ∧ 4 ≤ L := by
  omega

private theorem odd_source_geometry (L W N j v : Nat)
    (hW : W = L+1) (hN : N = L+2)
    (huv : j+2 < v) (hcentre : N = 2*v+1) :
    W = 2*v ∧ v ≤ W ∧ j+1 ≤ v ∧ 1 ≤ j+2 := by
  omega

private theorem seed_index (j : Nat) : j+2-1 = j+1 := by
  omega

private theorem last_phase_index (j v : Nat) :
    v-1-(j+1) = v-j-2 := by
  omega

private theorem odd_centre_branch (F V d : Nat)
    (hF : F = 7 ∨ F = 8) (hV : V = 10 ∨ V = 12 ∨ V = 18)
    (he : V = 2*(if d%2 = 0 then F-5 else 9-(F-5))) :
    F = 8 ∧ V = 12 ∧ d%2 = 1 := by
  by_cases hd : d%2 = 0
  · simp only [if_pos hd] at he
    rcases hF with hF | hF <;> omega
  · simp only [if_neg hd] at he
    rcases hF with hF | hF <;> omega

private theorem tail_even (j v : Nat)
    (huv : j+2 < v) (hphase : (v-j-2)%2 = 1) :
    (v-j-1)%2 = 0 := by
  omega

private theorem residue_of_carry_correction (G c d : Nat)
    (h : G = (if d%2 = 0 then 3 else 6)+9*c) :
    G%9 = (if d%2 = 0 then 3 else 6) := by
  by_cases hd : d%2 = 0
  · simp only [if_pos hd] at h ⊢
    omega
  · simp only [if_neg hd] at h ⊢
    omega

private theorem mod_nine_six_dvd_three (n : Nat) (h : n%9 = 6) : 3 ∣ n := by
  apply Nat.dvd_of_mod_eq_zero
  omega

private theorem source_exit_bound (L N v : Nat)
    (hN : N = L+2) (hv : 2*v < N) (hne : N ≠ 2*v+1) :
    2*v ≤ L := by
  omega

end P196.Actual196NongrowthAdjacency.ZeroGapSevenEightSourceCentre
