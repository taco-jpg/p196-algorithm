import P196.PeriodicCapReturn.LeftHeadNineCut
import P196.N228SpatialThreeBulk.Caps

/-! Necessary shared-head traces for original returning left caps.
The period and all cap rows are retained; no shorter row identity is imposed. -/
namespace PeriodicCapReturn.LeftHeadNine
open PeriodicCapGluing N152CarrySeparation
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def joinedHead (W : Nat → ResetTile) (P : Nat → List Nat) (t : Nat) : Nat :=
  (P t++(W t).word).headD 0

def joinedTail (W : Nat → ResetTile) (P : Nat → List Nat) (t : Nat) : List Nat :=
  (P t++(W t).word).tail

def joinedExit (W : Nat → ResetTile) (P : Nat → List Nat) (t : Nat) : Nat :=
  suffixExit W (joinedTail W P) t

private theorem joined_form (W : Nat → ResetTile) (P : Nat → List Nat) (t : Nat) :
    P t++(W t).word=joinedHead W P t::joinedTail W P t := by
  unfold joinedHead joinedTail
  have hn : P t++(W t).word≠[] := by
    intro hz
    have hh := congrArg List.length hz
    rw [List.length_append,(W t).head_form] at hh
    simp only [List.length_cons,List.length_nil] at hh
    omega
  cases hj : P t++(W t).word with
  | nil => exact (hn hj).elim
  | cons a A => rfl

/-- Complete cap checks imply the five physical traces. Every source
and target remains its independently indexed row of the original cap. -/
theorem left_caps_trace9 (period : Nat) (hp : 16<period)
    (W : Nat → ResetTile) (P : Nat → List Nat) (h : LeftCaps period W P) :
    Trace (joinedHead W P 9) (joinedHead W P 10) (joinedHead W P 11)
      (joinedHead W P 12) (joinedHead W P 13) (joinedHead W P 14) (joinedHead W P 15)
      (joinedExit W P 9) (joinedExit W P 11) (joinedExit W P 13) (joinedExit W P 15) ∧
    (joinedHead W P 9=14 → joinedExit W P 10=1) := by
  apply actual_trace9 W (joinedHead W P) (joinedTail W P)
  intro t hl hu
  have ht : t<period := by omega
  have hs : t+1<period := by omega
  have he := h t ht
  simpa only [Nat.mod_eq_of_lt hs,joined_form] using he

theorem left_caps_after_cut (period : Nat) (hp : 19<period)
    (W : Nat → ResetTile) (P : Nat → List Nat) (h : LeftCaps period W P) :
    (joinedHead W P 16≤6 ∨ (10≤joinedHead W P 16 ∧ joinedHead W P 16≤15)) ∧
    3≤joinedHead W P 17 ∧ joinedHead W P 17≤9 ∧
    7≤joinedHead W P 18 ∧ joinedHead W P 18≤18 ∧
    4≤joinedHead W P 19 ∧ joinedHead W P 19≤13 := by
  apply actual_after_cut W (joinedHead W P) (joinedTail W P)
  intro t hl hu
  have ht : t<period := by omega
  have hs : t+1<period := by omega
  have he := h t ht
  simpa only [Nat.mod_eq_of_lt hs,joined_form] using he

/-- Specialization to the full 684-row spatial-three cap predicate.
The premise includes the actual final edge from row683 to row0. -/
theorem spatial_trace684 (s : Nat) (P : Nat → List Nat)
    (h : LeftCaps 684 (fun t=>N228SpatialThreeBulk.tile t s) P) :
    let W := fun t=>N228SpatialThreeBulk.tile t s
    Trace (joinedHead W P 9) (joinedHead W P 10) (joinedHead W P 11)
      (joinedHead W P 12) (joinedHead W P 13) (joinedHead W P 14) (joinedHead W P 15)
      (joinedExit W P 9) (joinedExit W P 11) (joinedExit W P 13) (joinedExit W P 15) ∧
    (joinedHead W P 9=14 → joinedExit W P 10=1) :=
  left_caps_trace9 684 (by decide) _ P h

theorem spatial_after_cut684 (s : Nat) (P : Nat → List Nat)
    (h : LeftCaps 684 (fun t=>N228SpatialThreeBulk.tile t s) P) :
    let W := fun t=>N228SpatialThreeBulk.tile t s
    (joinedHead W P 16≤6 ∨ (10≤joinedHead W P 16 ∧ joinedHead W P 16≤15)) ∧
    3≤joinedHead W P 17 ∧ joinedHead W P 17≤9 ∧
    7≤joinedHead W P 18 ∧ joinedHead W P 18≤18 ∧
    4≤joinedHead W P 19 ∧ joinedHead W P 19≤13 :=
  left_caps_after_cut 684 (by decide) _ P h

private theorem joined_tail_form (W : Nat → ResetTile) (P : Nat → List Nat) (t : Nat) :
    joinedTail W P t=(joinedTail W P t).headD 0::(joinedTail W P t).tail := by
  have hn : joinedTail W P t≠[] := by
    intro hz
    have hh := joined_form W P t
    rw [hz] at hh
    have hl := congrArg List.length hh
    rw [List.length_append,(W t).head_form] at hl
    simp only [List.length_cons,List.length_nil] at hl
    omega
  cases hj : joinedTail W P t with
  | nil => exact (hn hj).elim
  | cons a A => rfl

/-- A second-coefficient restriction derived from the same actual cut
and the next three complete physical edges. Its carry is never chosen freely. -/
theorem left_caps_cut15_second (period : Nat) (hp : 19<period)
    (W : Nat → ResetTile) (P : Nat → List Nat) (h : LeftCaps period W P) :
    CutSecond ((joinedTail W P 15).headD 0)
      (exitCarry (joinedTail W P 15).tail.reverse (ResetTiles.leftFrameAt W 15).highIn) := by
  refine actual_cut15_second W (joinedHead W P) (joinedTail W P)
    ?_ _ _ (joined_tail_form W P 15)
  intro t hl hu
  have ht : t<period := by omega
  have hs : t+1<period := by omega
  have he := h t ht
  simpa only [Nat.mod_eq_of_lt hs,joined_form] using he

theorem spatial_cut15_second684 (s : Nat) (P : Nat → List Nat)
    (h : LeftCaps 684 (fun t=>N228SpatialThreeBulk.tile t s) P) :
    let W := fun t=>N228SpatialThreeBulk.tile t s
    CutSecond ((joinedTail W P 15).headD 0)
      (exitCarry (joinedTail W P 15).tail.reverse (ResetTiles.leftFrameAt W 15).highIn) :=
  left_caps_cut15_second 684 (by decide) _ P h

#print axioms left_caps_trace9
#print axioms left_caps_after_cut
#print axioms spatial_trace684
#print axioms spatial_after_cut684
#print axioms left_caps_cut15_second
#print axioms spatial_cut15_second684
end PeriodicCapReturn.LeftHeadNine
