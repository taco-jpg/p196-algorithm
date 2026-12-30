import P196.Boundaries.Seam76.PhaseThirtySixRightTail.CarryCut

namespace N76LiteralBridge
open N152CarrySeparation NeutralRunInverse
open MovingWall N76CycleLift
set_option Elab.async false

/-- Every original exact228 return uses one of these four correlated source
ports at phases33,109,185. The carry is the normalizer exit of the actual
prefix of that same seam word, not an independent existential bit. -/
theorem first228_phase33_right_pair (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (lap : Fin 3)
    (P : List Nat) (b a : Nat)
    (hQ : Q (33+76*lap.val)=P++[b,a]) :
    (b=0 ∧ a=2 ∧ exitCarry P 0=1) ∨
    (b=5 ∧ a=2 ∧ exitCarry P 0=0) ∨
    (b=10 ∧ a=6 ∧ exitCarry P 0=1) ∨
    (b=15 ∧ a=6 ∧ exitCarry P 0=0) := by
  let t := 33+76*lap.val
  have ht : t+4<228 := by dsimp [t]; omega
  have edge (i : Nat) (hi : i<4) :
      mwedgeOK 10 (localEdge (33+i) (Q (t+i)) (Q (t+i+1)))=true := by
    have e := h (t+i) (by omega)
    have hin : (t+i)%228=t+i := Nat.mod_eq_of_lt (by omega)
    have hout : (t+i+1)%228=t+i+1 := Nat.mod_eq_of_lt (by omega)
    change mwedgeOK 10 (localEdge (t+i)
      (Q ((t+i)%228)) (Q ((t+i+1)%228)))=true at e
    rw [hin,hout] at e
    have e' := (table_accept_iff_original_mod76 (t+i) (by omega) _ _).mpr e
    have hp : (t+i)%76=33+i := by dsimp [t]; omega
    rw [hp] at e'
    exact (table_accept_iff_original (33+i) (by omega) _ _).mp e'
  apply phase33_to36_right_pair P (Q (t+1)) (Q (t+2)) (Q (t+3)) (Q (t+4)) b a
  · simpa only [Nat.add_zero,show Q t=P++[b,a] from hQ] using edge 0 (by decide)
  · simpa only [Nat.add_assoc] using edge 1 (by decide)
  · simpa only [Nat.add_assoc] using edge 2 (by decide)
  · simpa only [Nat.add_assoc] using edge 3 (by decide)

#print axioms first228_phase33_right_pair
end N76LiteralBridge
