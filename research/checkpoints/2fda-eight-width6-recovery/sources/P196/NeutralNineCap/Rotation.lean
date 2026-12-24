import P196.NeutralNineCap.RootPenultimate
import P196.NeutralNineCap.RootTerminalFour

/-! Direct neutral-cap adapter for the whole-lap permutation already used by
N228LapRotation.rotated_first228 and UniformCapSymmetry.right_caps_rotateLaps.
Both cap rows and their arbitrary binary inlet stream are reindexed together.
All228 accepted edges, including the closing edge, remain in the predicate.
This is endpoint transport, not a new rotation principle or a shorter return.
-/
namespace NeutralNineCap

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse

set_option Elab.async false
set_option maxHeartbeats 2000000

/-- A multiple-of76 shift transports the entire neutral return, including
the original228 closing edge and the same actual inlet at each source. -/
theorem returning_neutral_rotate (C : Nat → Nat) (Q : Nat → List Nat)
    (h : ReturningNeutralRightCap C Q) (s : Nat) (hs : s%76=0) :
    ReturningNeutralRightCap (fun t => C ((t+s)%228))
      (fun t => Q ((t+s)%228)) := by
  intro t ht
  have hm : ((t+s)%228)%76=t%76 := by omega
  have hn : (((t+1)%228)+s)%228=(((t+s)%228)+1)%228 := by omega
  have hh := h ((t+s)%228) (Nat.mod_lt _ (by decide))
  simpa only [hm,hn] using hh

/-- The checked terminal4 and actual full/cap-only closing-exit0 restrictions
hold at all three real lap roots0,76,152. Their predecessor indices are
227,75,151 respectively; no separate cap or inlet is introduced. -/
theorem returning_neutral_lap_root_terminal (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (j : Fin 3) (P : List Nat) (a : Nat)
    (hroot : Q (76*j.val)=P++[a]) :
    a=4 ∧
      exitCarry ([9,9]++Q ((227+76*j.val)%228))
        (C ((227+76*j.val)%228))=0 ∧
      exitCarry (Q ((227+76*j.val)%228))
        (C ((227+76*j.val)%228))=0 := by
  have hj : 76*j.val<228 := by have hj := j.isLt; omega
  have hr := returning_neutral_rotate C Q h (76*j.val) (by omega)
  have hroot' : (fun t => Q ((t+76*j.val)%228)) 0=P++[a] := by
    simpa only [Nat.zero_add,Nat.mod_eq_of_lt hj] using hroot
  have ht := returning_neutral_root_terminal_four _ _ hr P a hroot'
  have he := returning_neutral_closing_cap_exit_zero _ _ hr P a hroot'
  exact ⟨ht.1,ht.2,he⟩

/-- The reused root-tail certificates apply to each actual lap root after
transporting the entire228-edge neutral return and its inlet sequence. -/
theorem returning_neutral_lap_root_penultimate (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (j : Fin 3) (P : List Nat) (x a : Nat)
    (hroot : Q (76*j.val)=P++[x,a]) : x=1 ∨ x=10 := by
  have hj : 76*j.val<228 := by have hj := j.isLt; omega
  have hr := returning_neutral_rotate C Q h (76*j.val) (by omega)
  have hroot' : (fun t => Q ((t+76*j.val)%228)) 0=P++[x,a] := by
    simpa only [Nat.zero_add,Nat.mod_eq_of_lt hj] using hroot
  exact returning_neutral_root_penultimate_options _ _ hr P x a hroot'

#print axioms returning_neutral_rotate
#print axioms returning_neutral_lap_root_terminal
#print axioms returning_neutral_lap_root_penultimate
end NeutralNineCap
