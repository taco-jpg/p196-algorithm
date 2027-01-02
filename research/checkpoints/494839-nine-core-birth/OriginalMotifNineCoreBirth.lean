import P196.OriginalMotifNineGrowthCore
import P196.OriginalMotifWidthBudget

/-!
Complete preserving-nine stock birth at a stripped right cap forces a
flat step and a literal front alias: fourteen at low carry zero, or
four at low carry one. Positive full phase returns must encounter one.
Every original cap, state, center and calendar is retained.
The path/singleton adapters below are literal NineGrowthCore reuse,
ultimately from qualified NineRightDefect and original constructors.
SOURCE_ONLY_UNCOMPILED. No cycle exclusion or actual196 attachment.
-/
namespace P196.OriginalMotifNineCoreBirth

open Agent107.FoldedTransducer
open P196.OriginalForwardImage
open P196.OriginalMotifCertificate
open P196.OriginalMotifCycleBudget
open P196.OriginalMotifPortBalance
open P196.OriginalMotifNineRightDefect
open P196.OriginalMotifNineGrowthCore
open P196.OriginalMotifWidthBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem path_overflow {s t : State} {xs ys : List Nat}
    (hp : PairPath s xs ys t) :
    t.overflow = s.overflow := by
  induction hp with
  | nil s => rfl
  | @cons s t u q xs ys he ht ih =>
    have hnext := congrArg State.overflow he.2.2.2.2
    change t.overflow = s.overflow at hnext
    exact ih.trans hnext

private theorem singleton_loop_data {s : State} {q : Nat}
    {ys : List Nat} (hp : PairPath s [q] ys s) :
    Transition s q s ∧ ys = [emit s q s.high] := by
  cases hp with
  | cons hst htail =>
    cases htail
    exact ⟨hst, rfl⟩

private theorem singleton_nine_loop_carries {s : State}
    (hp : PairPath s [9] [9] s) :
    s.low + s.high = 1 := by
  obtain ⟨hstep, houtput⟩ := singleton_loop_data hp
  have hhead := congrArg (fun xs : List Nat => xs.getD 0 0) houtput
  change (9 : Nat) = emit s 9 s.high at hhead
  have hmass := transition_mass_balance hstep
  rw [← hhead] at hmass
  omega

private theorem flat_nine_birth_head
    {s t : State} {xs ys : List Nat}
    (hloop : PairPath s [9] [9] s) (hf : s.overflow = 0)
    (hp : PairPath s xs ys t)
    (hcore : xs.head? ≠ some 9) (hfirst : ys.head? = some 9) :
    (s.low = 0 ∧ xs.head? = some 14) ∨
      (s.low = 1 ∧ xs.head? = some 4) := by
  have hc := singleton_nine_loop_carries hloop
  cases hp with
  | nil s =>
    change none = some 9 at hfirst
    cases hfirst
  | @cons s u t q qs zs he ht =>
    have hq : q ≠ 9 := by
      intro hq
      apply hcore
      rw [hq] <;> rfl
    change some (emit s q u.high) = some 9 at hfirst
    have hm := Option.some.inj hfirst
    have hem : emit s q u.high =
        (q + s.low) % 10 + (q + u.high) % 10 := by
      unfold emit
      rw [hf] <;> rfl
    rw [hem] at hm
    have hr := he.1
    have hu := he.2.2.1
    have hh := he.2.2.2.1
    by_cases hl : s.low = 0
    · have hhigh : s.high = 1 := by omega
      have h14 : q = 14 := by omega
      exact Or.inl ⟨hl, by change some q = some 14; rw [h14]⟩
    · have hlow : s.low = 1 := by omega
      have hhigh : s.high = 0 := by omega
      have h4 : q = 4 := by omega
      exact Or.inr ⟨hlow, by change some q = some 4; rw [h4]⟩

/-- Exact original right-front alias required by positive stock birth. -/
theorem nine_core_right_birth {a b : Frame} (e : MotifEdge a b)
    (hInput : a.motif = [9]) (hOutput : e.outMotif = [9])
    (hbridge : e.bridge = [])
    (hcore : a.right.head? ≠ some 9)
    (hgain : 0 < e.rightAdded) :
    e.overflow = 0 ∧
      ((e.port.low = 0 ∧ a.right.head? = some 14) ∨
        (e.port.low = 1 ∧ a.right.head? = some 4)) := by
  have hf : e.overflow = 0 := by
    have hb := e.start_valid
    by_cases hz : e.overflow = 0
    · exact hz
    · have hg : e.overflow = 1 := by omega
      have hn := nine_growth_core_right_gain_zero
        e hInput hOutput hg hbridge hcore
      omega
  have ho : e.port.overflow = 0 := by
    have hp := path_overflow e.prefixPath
    change e.port.overflow = e.overflow at hp
    exact hp.trans hf
  have hfinish : e.finish.overflow = 0 :=
    (path_overflow e.suffix).trans ho
  have hextra : terminalExtra e.finish a.center = none := by
    unfold terminalExtra
    rw [hfinish] <;> rfl
  have hb : b.motif = [9] := by
    simpa only [hbridge, hOutput, List.append_nil, List.nil_append] using
      e.bridge_layout
  have hlayout : e.outRight = motifPower [9] e.rightAdded ++ b.right := by
    simpa only [hbridge, hb, hextra, Option.toList_none,
      List.nil_append, List.append_nil] using e.right_layout
  have hfirst : e.outRight.head? = some 9 := by
    cases hn : e.rightAdded with
    | zero => omega
    | succ n =>
      have hh := congrArg List.head? hlayout
      rw [hn] at hh
      change e.outRight.head? = some 9 at hh
      exact hh
  have hloop : PairPath e.port [9] [9] e.port := by
    simpa only [hInput, hOutput] using e.loop
  exact ⟨hf, flat_nine_birth_head hloop ho e.suffix hcore hfirst⟩

/-- A complete positive returned nine phase cycle with stripped right
caps has a positive-gain flat phase at an actual fourteen/four alias.
There is no cap bound, fixed calendar, or actual196 entry assumption. -/
theorem nine_core_phase_return_has_alias {n : Nat}
    (C : MotifDynamics n) (i : Fin n) (p : Nat) (hp : 0 < p)
    (hphase : (certificateState C i 2 p).1 = i)
    (hInput : (C.frame i).motif = [9])
    (hcore : ∀ j, j < p →
      (C.frame (certificateState C i 2 j).1).right.head? ≠ some 9) :
    ∃ j, ∃ hj : j < p,
      0 < (C.edge (certificateState C i 2 j).1).added ∧
      (C.edge (certificateState C i 2 j).1).overflow = 0 ∧
      (((C.edge (certificateState C i 2 j).1).port.low = 0 ∧
          (C.frame (certificateState C i 2 j).1).right.head? = some 14) ∨
        ((C.edge (certificateState C i 2 j).1).port.low = 1 ∧
          (C.frame (certificateState C i 2 j).1).right.head? = some 4)) := by
  classical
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
  have hm := (returned_singleton_nine_phase_constraint
    p hp f e hreturn hInitial).1
  have hr := returning_cycle_rigid_left p f e hreturn j hj
  have ho : (e j hj).outMotif = [9] :=
    hr.2.2.2.1.trans (hm (j + 1) (by omega))
  have hne : (f (j + 1)).motif ≠ [] := by
    rw [hm (j + 1) (by omega)]
    intro h
    cases h
  have hleft := hr.2.2.1 hne
  have hsplit := (e j hj).added_split
  rw [hleft, Nat.zero_add] at hsplit
  have hright : 0 < (e j hj).rightAdded := by
    change 0 < (e j hj).added at hgain
    omega
  have hlocal := nine_core_right_birth (e j hj)
    (hm j (by omega)) ho hr.2.1 (hcore j hj) hright
  exact ⟨j, hj, hgain, hlocal⟩

#print axioms P196.OriginalMotifNineCoreBirth.nine_core_right_birth
#print axioms P196.OriginalMotifNineCoreBirth.nine_core_phase_return_has_alias

end P196.OriginalMotifNineCoreBirth
