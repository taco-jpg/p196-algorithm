import P196.Boundaries.Seam76.PhaseThirtySixRightTail.ExactPorts

namespace N76LiteralBridge
open N152CarrySeparation NeutralRunInverse
open MovingWall N76CycleLift
set_option Elab.async false

private theorem first228_segment_edge (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (phase steps : Nat)
    (hspan : phase+steps<76) (lap : Fin 3) (i : Nat) (hi : i<steps) :
    mwedgeOK 10 (localEdge (phase+i)
      (Q (phase+76*lap.val+i)) (Q (phase+76*lap.val+i+1)))=true := by
  let t := phase+76*lap.val+i
  have ht : t+1<228 := by dsimp [t]; omega
  have e := h t (by omega)
  change mwedgeOK 10 (localEdge t (Q (t%228)) (Q ((t+1)%228)))=true at e
  rw [Nat.mod_eq_of_lt (show t<228 by omega),Nat.mod_eq_of_lt ht] at e
  have e' := (table_accept_iff_original_mod76 t (by omega) _ _).mpr e
  have hp : t%76=phase+i := by dsimp [t]; omega
  rw [hp] at e'
  exact (table_accept_iff_original (phase+i) (by omega) _ _).mp e'

/-- The existing exact phase34 pair restriction holds on each independently
indexed lap of any original First228 return. -/
theorem first228_phase34_right_pair (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (lap : Fin 3)
    (P : List Nat) (b a : Nat)
    (hQ : Q (34+76*lap.val)=P++[b,a]) :
    (b=1 ∨ b=10) ∧ (a=4 ∨ a=13) := by
  let t := 34+76*lap.val
  apply phase34_to36_right_pair P (Q (t+1)) (Q (t+2)) (Q (t+3)) b a
  · simpa only [t,Nat.add_zero,hQ] using
      first228_segment_edge Q h 34 3 (by decide) lap 0 (by decide)
  · simpa only [Nat.add_assoc] using
      first228_segment_edge Q h 34 3 (by decide) lap 1 (by decide)
  · simpa only [Nat.add_assoc] using
      first228_segment_edge Q h 34 3 (by decide) lap 2 (by decide)

/-- The actual prefix carry at phases35,111,187 is tied to the last source
coefficient. No independent boundary carry is substituted. -/
theorem first228_phase35_right_tail (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (lap : Fin 3)
    (P : List Nat) (a : Nat)
    (hQ : Q (35+76*lap.val)=P++[a]) :
    (a=0 ∧ exitCarry P 0=1) ∨ (a=5 ∧ exitCarry P 0=0) := by
  let t := 35+76*lap.val
  apply phase35_to36_right_tail P (Q (t+1)) (Q (t+2)) a
  · simpa only [t,Nat.add_zero,hQ] using
      first228_segment_edge Q h 35 2 (by decide) lap 0 (by decide)
  · simpa only [Nat.add_assoc] using
      first228_segment_edge Q h 35 2 (by decide) lap 1 (by decide)

#print axioms first228_phase34_right_pair
#print axioms first228_phase35_right_tail
end N76LiteralBridge
