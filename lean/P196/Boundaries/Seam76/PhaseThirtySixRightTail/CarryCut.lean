import P196.Boundaries.Seam76.PhaseThirtySixRightTail.Basic
import P196.Boundaries.Seam76.LiteralBridge.PeriodicAdapter

namespace N76LiteralBridge
open N152CarrySeparation NeutralRunInverse
open MovingWall N76CycleLift
set_option Elab.async false

/-- The four exact source-side ports form one linear carry cut. -/
theorem phase33_to36_carry_cut (P Q34 Q35 Q36 Q37 : List Nat) (b a : Nat)
    (h33 : mwedgeOK 10 (localEdge 33 (P++[b,a]) Q34)=true)
    (h34 : mwedgeOK 10 (localEdge 34 Q34 Q35)=true)
    (h35 : mwedgeOK 10 (localEdge 35 Q35 Q36)=true)
    (h36 : mwedgeOK 10 (localEdge 36 Q36 Q37)=true) :
    2*b+10*exitCarry P 0=5*a := by
  have h := phase33_to36_right_pair P Q34 Q35 Q36 Q37 b a h33 h34 h35 h36
  rcases h with ⟨hb,ha,hc⟩|⟨hb,ha,hc⟩|⟨hb,ha,hc⟩|⟨hb,ha,hc⟩ <;> omega

/-- Every exact228 return satisfies this same-word boundary cut in all
three laps. No candidate or existence premise is supplied by this theorem. -/
theorem first228_phase33_carry_cut (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (lap : Fin 3)
    (P : List Nat) (b a : Nat)
    (hQ : Q (33+76*lap.val)=P++[b,a]) :
    2*b+10*exitCarry P 0=5*a := by
  let t := 33+76*lap.val
  have ht : t+4<228 := by dsimp [t]; omega
  have edge (i : Nat) (hi : i<4) :
      mwedgeOK 10 (localEdge (33+i) (Q (t+i)) (Q (t+i+1)))=true := by
    have e := h (t+i) (by omega)
    have hin : (t+i)%228=t+i := Nat.mod_eq_of_lt (by omega)
    have hout : (t+i+1)%228=t+i+1 := Nat.mod_eq_of_lt (by omega)
    change mwedgeOK 10 (localEdge (t+i) (Q ((t+i)%228)) (Q ((t+i+1)%228)))=true at e
    rw [hin,hout] at e
    have e' := (table_accept_iff_original_mod76 (t+i) (by omega) _ _).mpr e
    have hp : (t+i)%76=33+i := by dsimp [t]; omega
    rw [hp] at e'
    exact (table_accept_iff_original (33+i) (by omega) _ _).mp e'
  apply phase33_to36_carry_cut P (Q (t+1)) (Q (t+2)) (Q (t+3)) (Q (t+4)) b a
  · simpa only [Nat.add_zero,show Q t=P++[b,a] from hQ] using edge 0 (by decide)
  · simpa only [Nat.add_assoc] using edge 1 (by decide)
  · simpa only [Nat.add_assoc] using edge 2 (by decide)
  · simpa only [Nat.add_assoc] using edge 3 (by decide)

#print axioms phase33_to36_carry_cut
#print axioms first228_phase33_carry_cut
end N76LiteralBridge
