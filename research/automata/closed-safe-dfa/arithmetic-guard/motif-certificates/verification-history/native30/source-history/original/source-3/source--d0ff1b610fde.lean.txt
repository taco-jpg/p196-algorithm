import P196.OriginalMotifNineRightCore
import P196.OriginalMotifNineCoreBirth

/-!
A positive complete returned nine path encounters a flat right-front
alias after maximal right-nine removal. No phasewise stripped-cap
hypothesis is imposed on the original path.

The original total gain is retained by returned_nine_right_core.
The finite positive-sum selection below is credited reuse of the
CoreBirth consumer's local argument. The phase adapter reuses its
public WidthBudget/CycleBudget composition. The local carry proof is
used only through nine_core_right_birth.

Original ports and overflow are transported from the complete core
edges. Positive normalized gain need not be positive original gain.
SOURCE_ONLY_UNCOMPILED. No cap bound, actual196 entry, or cycle
existence/exclusion is asserted.
-/
namespace P196.OriginalMotifNineCanonicalAlias

open Agent107.FoldedTransducer
open P196.OriginalMotifCertificate
open P196.OriginalMotifPrefixCycle
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifNineRightCore
open P196.OriginalMotifNineCoreBirth
open P196.OriginalMotifWidthBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem core_head_ne_nine (a : Frame) :
    (rightNineCore a).right.head? ≠ some 9 := by
  cases hright : (rightNineCore a).right with
  | nil =>
    intro h
    cases h
  | cons q qs =>
    intro h
    have hq : q = 9 := Option.some.inj h
    apply (right_nine_core_spec a).2.1 qs
    simpa only [hq] using hright

/-- Positive total gain on a supplied complete returned nine path
forces an original flat phase at a canonical fourteen/four boundary.
The original caps need not already be stripped. -/
theorem returned_nine_core_alias_of_positive_gain
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)))
    (hreturn : f p = f 0) (hInitial : (f 0).motif = [9])
    (gOriginal : Nat → Nat)
    (hgOriginal : ∀ j (hj : j < p), gOriginal j = (e j hj).added)
    (hpositive : 0 < budgetSum gOriginal p) :
    ∃ j, ∃ hj : j < p,
      (e j hj).overflow = 0 ∧
      (((e j hj).port.low = 0 ∧
          (rightNineCore (f j)).right.head? = some 14) ∨
        ((e j hj).port.low = 1 ∧
          (rightNineCore (f j)).right.head? = some 4)) := by
  classical
  obtain ⟨v, hreturnV, hframe, hfields, hbudget⟩ :=
    returned_nine_right_core p hp f e hreturn hInitial
  let g : Nat → Nat := fun j =>
    if hj : j < p then (v j hj).added else 0
  have hg : ∀ j (hj : j < p), g j = (v j hj).added := by
    intro j hj
    simp only [g, dif_pos hj]
  have hsumEq := hbudget gOriginal g hgOriginal hg
  have hgpositive : 0 < budgetSum g p := by omega
  have hbirth : ∃ j, j < p ∧ 0 < g j := by
    apply Classical.byContradiction
    intro hnone
    have hz : ∀ j, j < p → g j = 0 := by
      intro j hj
      have hn : ¬ 0 < g j := by
        intro hpos
        exact hnone ⟨j, hj, hpos⟩
      omega
    have hsum : ∀ t, t ≤ p → budgetSum g t = 0 := by
      intro t
      induction t with
      | zero =>
        intro _
        rfl
      | succ t ih =>
        intro ht
        rw [budgetSum, ih (by omega), hz t (by omega)]
    have hzero := hsum p (Nat.le_refl p)
    omega
  obtain ⟨j, hj, hgain⟩ := hbirth
  rw [hg j hj] at hgain
  have hr := returning_cycle_rigid_left p
    (fun j => rightNineCore (f j)) v hreturnV j hj
  have hInputV : (rightNineCore (f j)).motif = [9] :=
    (hframe j (Nat.le_of_lt hj)).2.1
  have hTargetV : (rightNineCore (f (j + 1))).motif = [9] :=
    (hframe (j + 1) (by omega)).2.1
  have hOutputV : (v j hj).outMotif = [9] :=
    hr.2.2.2.1.trans hTargetV
  have hne : (rightNineCore (f (j + 1))).motif ≠ [] := by
    rw [hTargetV]
    intro h
    cases h
  have hleft := hr.2.2.1 hne
  have hsplit := (v j hj).added_split
  rw [hleft, Nat.zero_add] at hsplit
  have hright : 0 < (v j hj).rightAdded := by omega
  have hlocal := nine_core_right_birth (v j hj)
    hInputV hOutputV hr.2.1 (core_head_ne_nine (f j)) hright
  have hOverflow := (hfields j hj).1
  have hPort := (hfields j hj).2.1
  refine ⟨j, hj, ?_, ?_⟩
  · exact hOverflow.symm.trans hlocal.1
  · simpa only [hPort] using hlocal.2

/-- Every positive complete nine phase return has an original flat
phase whose canonical right cap begins at the exact low-carry alias.
No stripped-right premise, safety premise, or actual entry is used. -/
theorem nine_phase_return_has_core_alias {n : Nat}
    (C : MotifDynamics n) (i : Fin n) (p : Nat) (hp : 0 < p)
    (hphase : (certificateState C i 2 p).1 = i)
    (hInput : (C.frame i).motif = [9]) :
    ∃ j, ∃ hj : j < p,
      (C.edge (certificateState C i 2 j).1).overflow = 0 ∧
      (((C.edge (certificateState C i 2 j).1).port.low = 0 ∧
          (rightNineCore (C.frame
            (certificateState C i 2 j).1)).right.head? = some 14) ∨
        ((C.edge (certificateState C i 2 j).1).port.low = 1 ∧
          (rightNineCore (C.frame
            (certificateState C i 2 j).1)).right.head? = some 4)) := by
  let f : Nat → Frame := fun j => C.frame (certificateState C i 2 j).1
  let e : ∀ j, j < p → MotifEdge (f j) (f (j + 1)) :=
    fun j _ => C.edge (certificateState C i 2 j).1
  let g : Nat → Nat := fun j =>
    (C.edge (certificateState C i 2 j).1).added
  let x : Nat → Nat := fun j =>
    (terminalExtra (C.edge (certificateState C i 2 j).1).finish
      (C.frame (certificateState C i 2 j).1).center).toList.length
  have hreturn : f p = f 0 := congrArg C.frame hphase
  have hInitial : (f 0).motif = [9] := hInput
  have hpositive := (motif_phase_terminal_frequency
    C i p hp hphase x (fun _ _ => rfl)).1
  have hbudget := returning_cycle_terminal_budget p f e hreturn g x
    (fun _ _ => rfl) (fun _ _ => rfl)
  have hlen : (f 0).motif.length = 1 := by
    rw [hInitial] <;> rfl
  rw [hlen, Nat.one_mul] at hbudget
  have hgpositive : 0 < budgetSum g p := by omega
  exact returned_nine_core_alias_of_positive_gain
    p hp f e hreturn hInitial g (fun _ _ => rfl) hgpositive

#print axioms P196.OriginalMotifNineCanonicalAlias.returned_nine_core_alias_of_positive_gain
#print axioms P196.OriginalMotifNineCanonicalAlias.nine_phase_return_has_core_alias

end P196.OriginalMotifNineCanonicalAlias
