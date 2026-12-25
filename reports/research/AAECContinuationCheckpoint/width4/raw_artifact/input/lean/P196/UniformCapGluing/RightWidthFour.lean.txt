import P196.UniformCapAccounting.AutomaticWidth
import P196.UniformCapGluing.RightTerminalSuffix

set_option warningAsError true

/-!
Uncompiled source proposal: exclude width4 in the original rotation-zero
uniform-six Right228 interface. Only the published automatic-width, charge,
terminal-suffix and complete Accept Boolean reflection are imported.

The finite obligations range over the existing arithmetic root cases. They
evaluate the original full physical windows, stop at the first rejected
window, and include the actual 227-to-0 return. No prefix graph, new graph
certificate, solver frontier, half-period equality or cap-width hypothesis
is inserted into the public theorem.

This file has not been compiled or evaluated. In particular, the finite
checks below are proposed kernel obligations, not observed results.
-/
namespace N76RightWidthFour

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapAccounting N76RightTerminalSuffix
open N76LiteralBridge Agent2Exterior

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem returning_right (R : Nat → List Nat) (h : Right228 R 0) :
    ReturningRightCap 0 R := by
  intro t ht
  simpa only [rightCapStep, value_eq, carry_eq, digit_eq,
    Nat.mod_eq_of_lt ht, sixValue_mod228] using h t ht

private theorem list_of_length_four (W : List Nat) (hw : W.length=4) :
    ∃ a b c d, W=[a,b,c,d] := by
  cases W with
  | nil => simp at hw
  | cons a A =>
    cases A with
    | nil => simp at hw
    | cons b B =>
      cases B with
      | nil => simp at hw
      | cons c C =>
        cases C with
        | nil => simp at hw
        | cons d D =>
          have hDlen : D.length=0 := by
            simp only [List.length_cons] at hw
            omega
          have hD : D=[] := List.length_eq_zero_iff.mp hDlen
          subst D
          exact ⟨a,b,c,d,rfl⟩

private def phaseFrame (t : Nat) : CapFrame :=
  rightFrame (tableFrame (t%76)) (sixCarry 0 t) (sixDigit 0 t)
    (sixValue 0 ((t+1)%228))

private def collar (t : Nat) : List Nat :=
  [sixValue 0 t,sixValue 0 t]

/-- Read only the four free cells of the actual raw target. This is a
candidate projection; the complete Accept predicate is checked separately. -/
private def projected4 (t : Nat) (Q : List Nat) : List Nat :=
  ((frameWindow (phaseFrame t) (collar t++Q)).drop
    ((phaseFrame t).targetLeft.length+2)).take 4

private def point4B (t : Nat) (Q : List Nat) : Bool :=
  acceptB (phaseFrame t) (collar t++Q)
    (collar ((t+1)%228)++projected4 t Q)

/-- All four parts of Accept are tested at every original edge; the base
case retains the literal return to the supplied root. -/
private def loop4B : Nat → Nat → List Nat → List Nat → Bool
  | 0, _, Q, root => decide (Q=root)
  | n+1, t, Q, root => point4B t Q && loop4B n (t+1) (projected4 t Q) root

/-- The projection follows from the full accepted window and its actual
target width. No arbitrary next row or carry is chosen. -/
private theorem projected4_actual (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228, (R t).length=4)
    (t : Nat) (ht : t<228) :
    projected4 t (R t)=R ((t+1)%228) := by
  have he : frameWindow (phaseFrame t) (collar t++R t)=
      (phaseFrame t).targetLeft++
        ((collar ((t+1)%228)++R ((t+1)%228))++
          (phaseFrame t).targetRight) := by
    simpa only [phaseFrame,collar,List.append_assoc] using (h t ht).2.2.1
  have hn : (R ((t+1)%228)).length=4 :=
    hw ⟨(t+1)%228,Nat.mod_lt _ (by decide)⟩
  unfold projected4
  rw [he,List.drop_append]
  simp only [collar,List.cons_append,List.nil_append,
    List.drop_succ_cons,List.drop_zero]
  rw [List.take_append_of_le_length (show 4≤(R ((t+1)%228)).length by omega)]
  exact List.take_of_length_le (show (R ((t+1)%228)).length≤4 by omega)

private theorem point4B_actual (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228, (R t).length=4)
    (t : Nat) (ht : t<228) : point4B t (R t)=true := by
  unfold point4B
  rw [projected4_actual R h hw t ht]
  exact (acceptB_iff _ _ _).mpr (h t ht)

/-- An actual original orbit passes the deterministic finite check. The
induction uses R(t mod228), so its final target is R0 rather than R228. -/
private theorem loop4B_actual (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ t : Fin 228, (R t).length=4) :
    ∀ (n t : Nat), t+n=228 → loop4B n t (R (t%228)) (R 0)=true := by
  intro n
  induction n with
  | zero =>
    intro t he
    have ht : t=228 := by omega
    subst t
    simp [loop4B]
  | succ n ih =>
    intro t he
    have ht : t<228 := by omega
    have hm : t%228=t := Nat.mod_eq_of_lt ht
    have hp := point4B_actual R h hw t ht
    have hq := projected4_actual R h hw t ht
    change (point4B t (R (t%228)) &&
      loop4B n (t+1) (projected4 t (R (t%228))) (R 0))=true
    rw [hm,hp,hq]
    simpa only [Bool.true_and] using ih (t+1) (by omega)

private def rootRejectedB (a b c : Nat) : Bool :=
  if ((a : Int)-((b : Int)-((c : Int)-4)))%11=10 then
    !(loop4B 228 0 [a,b,c,4] [a,b,c,4])
  else true

private def rowRejectedB (a : Nat) : Bool :=
  (List.finRange 19).all (fun b =>
    rootRejectedB a b.val 1 && rootRejectedB a b.val 10)

-- Nineteen independent Boolean obligations bound the proof term per row.
-- These are unexecuted proposals; no accepted finite result is claimed.

private theorem rowRejected00 : rowRejectedB 0=true := by
  decide +kernel

private theorem rowRejected01 : rowRejectedB 1=true := by
  decide +kernel

private theorem rowRejected02 : rowRejectedB 2=true := by
  decide +kernel

private theorem rowRejected03 : rowRejectedB 3=true := by
  decide +kernel

private theorem rowRejected04 : rowRejectedB 4=true := by
  decide +kernel

private theorem rowRejected05 : rowRejectedB 5=true := by
  decide +kernel

private theorem rowRejected06 : rowRejectedB 6=true := by
  decide +kernel

private theorem rowRejected07 : rowRejectedB 7=true := by
  decide +kernel

private theorem rowRejected08 : rowRejectedB 8=true := by
  decide +kernel

private theorem rowRejected09 : rowRejectedB 9=true := by
  decide +kernel

private theorem rowRejected10 : rowRejectedB 10=true := by
  decide +kernel

private theorem rowRejected11 : rowRejectedB 11=true := by
  decide +kernel

private theorem rowRejected12 : rowRejectedB 12=true := by
  decide +kernel

private theorem rowRejected13 : rowRejectedB 13=true := by
  decide +kernel

private theorem rowRejected14 : rowRejectedB 14=true := by
  decide +kernel

private theorem rowRejected15 : rowRejectedB 15=true := by
  decide +kernel

private theorem rowRejected16 : rowRejectedB 16=true := by
  decide +kernel

private theorem rowRejected17 : rowRejectedB 17=true := by
  decide +kernel

private theorem rowRejected18 : rowRejectedB 18=true := by
  decide +kernel

private theorem all_rows_rejected : ∀ a : Fin 19, rowRejectedB a.val=true :=
  (Fin.cases rowRejected00 (Fin.cases rowRejected01 (Fin.cases rowRejected02 (Fin.cases rowRejected03 (Fin.cases rowRejected04 (Fin.cases rowRejected05 (Fin.cases rowRejected06 (Fin.cases rowRejected07 (Fin.cases rowRejected08 (Fin.cases rowRejected09 (Fin.cases rowRejected10 (Fin.cases rowRejected11 (Fin.cases rowRejected12 (Fin.cases rowRejected13 (Fin.cases rowRejected14 (Fin.cases rowRejected15 (Fin.cases rowRejected16 (Fin.cases rowRejected17 (Fin.cases rowRejected18 (fun i : Fin 0 => Fin.elim0 i))))))))))))))))))))

private theorem root_rejected (a b c : Nat) (ha : a<19) (hb : b<19)
    (hc : c=1 ∨ c=10)
    (hcharge : ((a : Int)-((b : Int)-((c : Int)-4)))%11=10) :
    loop4B 228 0 [a,b,c,4] [a,b,c,4]=false := by
  let af : Fin 19 := ⟨a,ha⟩
  let bf : Fin 19 := ⟨b,hb⟩
  have hrow := all_rows_rejected af
  unfold rowRejectedB at hrow
  have hboth : rootRejectedB a b 1=true ∧ rootRejectedB a b 10=true :=
    Bool.and_eq_true_iff.mp
      ((List.all_eq_true.mp hrow) bf
        (show bf ∈ List.ofFn (fun i : Fin 19 => i) from
          List.mem_ofFn.mpr ⟨bf,rfl⟩))
  rcases hc with hc | hc
  · subst c
    have hr := hboth.1
    rw [rootRejectedB,if_pos hcharge] at hr
    simpa only [Bool.not_eq_true'] using hr
  · subst c
    have hr := hboth.2
    rw [rootRejectedB,if_pos hcharge] at hr
    simpa only [Bool.not_eq_true'] using hr

/-- No original rotation-zero Right228 cap has root width4. The constant
width fact, charge and terminal classifications remain imported results. -/
theorem right228_root_width_ne_four (R : Nat → List Nat) (h : Right228 R 0) :
    (R 0).length≠4 := by
  intro hw
  obtain ⟨a,b,c,d,hr⟩ := list_of_length_four (R 0) hw
  have hd := (right228_root_terminal_four R 0 h [a,b,c] d hr).1
  subst d
  have hc := right228_root_penultimate_options R 0 h [a,b] c 4 hr
  have ha : a<19 := by
    have hh := (h 0 (by decide)).1 a (by simp [hr])
    omega
  have hb : b<19 := by
    have hh := (h 0 (by decide)).1 b (by simp [hr])
    omega
  have hreturn := returning_right R h
  have hwidth := returning_right_constant_width 0 R hreturn
  have hw4 : ∀ t : Fin 228, (R t).length=4 := by
    intro t
    exact (hwidth t.val t.isLt).trans hw
  have hcharge := returning_right_root_charge (0 : Fin 6) R hwidth hreturn
  rw [hr] at hcharge
  simp [alternatingSum,rightRootResidue] at hcharge
  have hreject := root_rejected a b c ha hb hc hcharge
  have hpass := loop4B_actual R h hw4 228 0 (by decide)
  change loop4B 228 0 (R 0) (R 0)=true at hpass
  rw [hr,hreject] at hpass
  cases hpass

/-- The root result also excludes width4 at any one original phase. -/
theorem right228_phase_width_ne_four (R : Nat → List Nat) (h : Right228 R 0)
    (t : Fin 228) : (R t).length≠4 := by
  intro hw
  have hwidth := returning_right_constant_width 0 R (returning_right R h)
  exact right228_root_width_ne_four R h
    ((hwidth t.val t.isLt).symm.trans hw)

#print axioms right228_root_width_ne_four
#print axioms right228_phase_width_ne_four
end N76RightWidthFour

