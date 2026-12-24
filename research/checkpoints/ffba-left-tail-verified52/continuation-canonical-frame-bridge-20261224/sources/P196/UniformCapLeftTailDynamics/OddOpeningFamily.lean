import P196.UniformCapAccounting.AutomaticWidth
import P196.UniformCapGluing.SixChecker

/-! Existing LEFT charge reduces a fixed width-six family to two roots.
Both have six complete accepted edges, then a phase-six collar mismatch.
The interface is standalone ReturningLeftCap, not original First228. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge Agent2Exterior
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def oddOpeningSeconds : List Nat := [1,3,5,7,9,11,13,15,17]
def oddOpeningRoot (y : Nat) : List Nat := [17,y,0,6,6,2]

theorem odd_opening_phase0_charge : leftPhaseResidue 6 0 0=1 := by
  decide +kernel

private theorem bounded_second_charge_checked :
    ∀ y : Fin 19, alternatingSum (oddOpeningRoot y.val)%11=1 →
      y.val=3 ∨ y.val=14 := by
  decide +kernel

/-- The full actual return supplies this charge restriction. -/
theorem returning_left_opening_second (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (y : Nat) (hy : y≤18)
    (hroot : Q 0=oddOpeningRoot y) : y=3 ∨ y=14 := by
  have hc := returning_left_all_phase_charge_automatic 0 Q h ⟨0,by decide⟩
  change alternatingSum (Q 0)%11=leftPhaseResidue (Q 0).length 0 0 at hc
  rw [hroot] at hc
  have hlen : (oddOpeningRoot y).length=6 := rfl
  rw [hlen,odd_opening_phase0_charge] at hc
  exact bounded_second_charge_checked ⟨y,by omega⟩ hc

theorem returning_left_odd_opening_second (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (y : Nat) (hy : y∈oddOpeningSeconds)
    (hroot : Q 0=oddOpeningRoot y) : y=3 := by
  have hybound : y≤18 := by
    have hh := hy
    simp only [oddOpeningSeconds,List.mem_cons,List.not_mem_nil,or_false] at hh
    omega
  rcases returning_left_opening_second Q h y hybound hroot with hy3 | hy14
  · exact hy3
  · subst y
    simp [oddOpeningSeconds] at hy

def openingSecond (i : Fin 2) : Nat := if i.val=0 then 3 else 14

def openingTrace (i : Fin 2) : List (List Nat) :=
  if i.val=0 then
    [[17,3,0,6,6,2], [12,11,3,6,12,8], [6,3,7,13,4,17],
     [10,9,10,11,8,12], [2,0,2,3,18,5], [3,2,2,5,12,14], [7,4,4,11,5,10]]
  else
    [[17,14,0,6,6,2], [12,13,5,6,12,8], [6,7,11,13,4,17],
     [10,13,9,6,8,12], [2,7,9,13,17,5], [3,9,17,3,12,13], [8,9,14,8,5,8]]

def openingPhase6Raw (i : Fin 2) : List Nat :=
  if i.val=0 then [8,11,8,6,7,6,3,4,4]
  else [9,18,4,13,13,13,10,4,4]

private theorem opening_trace_initial : ∀ i : Fin 2,
    (openingTrace i).getD 0 []=oddOpeningRoot (openingSecond i) := by
  decide +kernel

private theorem opening_trace_checked : ∀ i : Fin 2, ∀ t : Fin 6,
    acceptB (leftFrame (tableFrame (t.val%76))
      (uniformCarry t.val 0) (uniformDigit t.val 0) (uniformValue (t.val+1) 0))
      ((openingTrace i).getD t.val []++[uniformValue t.val 0,uniformValue t.val 0])
      ((openingTrace i).getD (t.val+1) []++
        [uniformValue (t.val+1) 0,uniformValue (t.val+1) 0])=true := by
  decide +kernel

/-- All twelve displayed edges retain the complete actual checker. -/
theorem opening_trace_accepted (i : Fin 2) (t : Fin 6) :
    leftCapStep t.val 0 ((openingTrace i).getD t.val [])
      ((openingTrace i).getD (t.val+1) []) := by
  exact (acceptB_iff _ _ _).mp (opening_trace_checked i t)

theorem opening_phase6_interfaces : ∀ i : Fin 2,
    exitCarry ((openingTrace i).getD 6 []++[2,2]) (tableFrame 6).lowIn=0 ∧
    exitCarry ((openingTrace i).getD 6 []++[2,2]).reverse 0=0 ∧
    (tableFrame 6).prefix0=true := by
  decide +kernel

theorem opening_phase6_window : ∀ i : Fin 2,
    frameWindow (leftFrame (tableFrame 6) 0 2 4)
      ((openingTrace i).getD 6 []++[2,2])=openingPhase6Raw i := by
  decide +kernel

private theorem opening_phase6_bad_collar : ∀ i : Fin 2,
    (openingPhase6Raw i).reverse.take 3≠[4,4,4] := by
  decide +kernel

/-- The two target collars and the physical right pad require [4,4,4]. -/
theorem opening_phase6_no_successor (i : Fin 2) (Z : List Nat) :
    ¬ Accept (leftFrame (tableFrame 6) 0 2 4)
      ((openingTrace i).getD 6 []++[2,2]) (Z++[4,4]) := by
  intro h
  have hw := h.2.2.1
  rw [opening_phase6_window i] at hw
  change openingPhase6Raw i=[]++(Z++[4,4])++[4] at hw
  have hr := congrArg (fun L : List Nat => L.reverse.take 3) hw
  have he : (openingPhase6Raw i).reverse.take 3=[4,4,4] := by
    simpa [List.reverse_append] using hr
  exact opening_phase6_bad_collar i he

private theorem left_step_target_unique (t r : Nat) (A B C : List Nat)
    (hB : leftCapStep t r A B) (hC : leftCapStep t r A C) : B=C := by
  have he := hB.2.2.1.symm.trans hC.2.2.1
  simp only [List.append_assoc] at he
  exact List.append_cancel_right (List.append_cancel_left he)

/-- Actual acceptance forces each shared row by ordinary list cancellation. -/
private theorem opening_trace_forced (i : Fin 2) (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (hroot : Q 0=oddOpeningRoot (openingSecond i)) :
    ∀ n, n≤6 → Q n=(openingTrace i).getD n [] := by
  intro n
  induction n with
  | zero =>
    intro _
    exact hroot.trans (opening_trace_initial i).symm
  | succ n ih =>
    intro hn
    have hn6 : n<6 := by omega
    have hp := ih (by omega)
    have hn228 : n<228 := by omega
    have hnext228 : n+1<228 := by omega
    have hs := h n hn228
    rw [Nat.mod_eq_of_lt hn228,Nat.mod_eq_of_lt hnext228,hp] at hs
    exact left_step_target_unique n 0 _ _ _ hs
      (opening_trace_accepted i ⟨n,hn6⟩)

theorem returning_left_no_opening_survivor (i : Fin 2) (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) : Q 0≠oddOpeningRoot (openingSecond i) := by
  intro hroot
  have h6 := opening_trace_forced i Q h hroot 6 (by decide)
  have hs := h 6 (by decide)
  change Accept (leftFrame (tableFrame 6) 0 2 4)
    (Q 6++[2,2]) (Q 7++[4,4]) at hs
  rw [h6] at hs
  exact opening_phase6_no_successor i (Q 7) hs

/-- Every bounded second coefficient is excluded, without a predecessor
 template, original-cycle premise, or companion RIGHT cap. -/
theorem returning_left_no_opening_family (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (y : Nat) (hy : y≤18) :
    Q 0≠oddOpeningRoot y := by
  intro hroot
  rcases returning_left_opening_second Q h y hy hroot with hy3 | hy14
  · subst y
    exact returning_left_no_opening_survivor ⟨0,by decide⟩ Q h hroot
  · subst y
    exact returning_left_no_opening_survivor ⟨1,by decide⟩ Q h hroot

theorem returning_left_no_odd_opening_family (Q : Nat → List Nat)
    (h : ReturningLeftCap 0 Q) (y : Nat) (hy : y∈oddOpeningSeconds) :
    Q 0≠oddOpeningRoot y := by
  have hybound : y≤18 := by
    simp only [oddOpeningSeconds,List.mem_cons,List.not_mem_nil,or_false] at hy
    omega
  exact returning_left_no_opening_family Q h y hybound

theorem checked_left_no_opening_family (rows : List (List Nat))
    (h : leftRowsB 0 rows=true) (y : Nat) (hy : y≤18) :
    rowFn rows 0≠oddOpeningRoot y := by
  exact returning_left_no_opening_family (rowFn rows)
    (returning_left_of_checked 0 rows h) y hy

theorem checked_left_no_odd_opening_family (rows : List (List Nat))
    (h : leftRowsB 0 rows=true) (y : Nat) (hy : y∈oddOpeningSeconds) :
    rowFn rows 0≠oddOpeningRoot y := by
  exact returning_left_no_odd_opening_family (rowFn rows)
    (returning_left_of_checked 0 rows h) y hy

#print axioms odd_opening_phase0_charge
#print axioms returning_left_opening_second
#print axioms returning_left_odd_opening_second
#print axioms opening_trace_accepted
#print axioms opening_phase6_interfaces
#print axioms opening_phase6_window
#print axioms opening_phase6_no_successor
#print axioms returning_left_no_opening_survivor
#print axioms returning_left_no_opening_family
#print axioms returning_left_no_odd_opening_family
#print axioms checked_left_no_opening_family
#print axioms checked_left_no_odd_opening_family
end UniformCapLeftTailDynamics
