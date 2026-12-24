import P196.Boundaries.UniformCaps.NeutralNineCap.RootTerminalFour
import P196.Boundaries.Seam228.RootSuffixCarry.RootTwoGate

/-! Neutral-cap adapter of the existing RootTwoGate tail restriction.
The actual closing edge first supplies terminal4. The existing first-three-
edge certificates are then reused with the arbitrary actual neutral inlets.
No generic tail classification or finite propagation table is reproved.
-/
namespace NeutralNineCap

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RootSuffixObstruction N76RootSuffixCarry

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem original_even_window (t c : Nat) (R Z : List Nat)
    (ht : t=0 ∨ t=2) (hc : c≤1)
    (ha : Accept (rightFrame (tableFrame t) c (9*c) 9)
      ([9,9]++R) ([9,9]++Z)) :
    window ([9,9]++R) c 1 [exitCarry ([9,9]++R) c] [9*c] [] =
      ([9,9]++Z)++[if t=0 then 5 else 2] := by
  have hb := exit_bound ([9,9]++R) c hc ha.1
  have he : exitCarry ([9,9]++R) c=0 ∨ exitCarry ([9,9]++R) c=1 := by omega
  rcases ht with rfl|rfl <;> rcases he with he|he
  all_goals
    simp only [List.cons_append,List.nil_append] at he
    simpa [frameWindow,rightFrame,frame0_eq,frame2_eq,f0,f2,he] using ha.2.2.1

private theorem original_odd_window (c : Nat) (R Z : List Nat)
    (hc : c≤1)
    (ha : Accept (rightFrame (tableFrame 1) c (9*c) 9)
      ([9,9]++R) ([9,9]++Z)) :
    window ([9,9]++R) c 0 [5+exitCarry ([9,9]++R) c] [] [5] =
      ([9,9]++Z)++[10] := by
  have hb := exit_bound ([9,9]++R) c hc ha.1
  have he : exitCarry ([9,9]++R) c=0 ∨ exitCarry ([9,9]++R) c=1 := by omega
  rcases he with he|he
  all_goals
    simp only [List.cons_append,List.nil_append] at he
    simpa [frameWindow,rightFrame,frame1_eq,f1,he] using ha.2.2.1

/-- The actual closing edge supplies terminal4; the existing first-three-
edge certificates then force the root penultimate coefficient to be1 or10.
Every incoming neutral low carry remains its arbitrary actual binary value.
No constant-width or modular-charge premise is used. -/
theorem returning_neutral_root_penultimate_options (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (P : List Nat) (x a : Nat) (hroot : Q 0=P++[x,a]) :
    x=1 ∨ x=10 := by
  by_cases hx1 : x=1
  · exact Or.inl hx1
  by_cases hx10 : x=10
  · exact Or.inr hx10
  have hbad : ¬ (x=1 ∨ x=10) := by omega
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have hxb : x≤18 := h0.2.1 x (by simp [hroot])
  let xf : Fin 19 := ⟨x,by omega⟩
  have ha4 := (returning_neutral_root_terminal_four C Q h (P++[x]) a
    (by simpa only [List.append_assoc,List.singleton_append] using hroot)).1
  subst a
  have hw0 := original_even_window 0 (C 0) (Q 0) (Q 1)
    (Or.inl rfl) h0.1 h0.2
  have hp0 : ([9,9]++Q 0)=([9,9]++P)++[x,4] := by
    rw [hroot,List.append_assoc]
  rw [hp0] at hw0
  have hb0 : bounded (([9,9]++P)++[x,4]) := by
    rw [← hp0]
    exact h0.2.1
  have ht1 := even_step ([9,9]++P) [x,4] ([9,9]++Q 1)
    (C 0) 1 0 (9*C 0) 5 h0.1 hb0 (by simp)
    (by simpa only [Nat.zero_add,ite_true] using hw0)
    RootTwoGate.bad1 (fun c => RootTwoGate.check0 xf c hbad)
  obtain ⟨S,hS,P1,hX1⟩ := ht1
  have hc1 := RootTwoGate.check1 S hS
  have hw1 := original_odd_window (C 1) (Q 1) (Q 2) h1.1 h1.2
  rw [hX1] at hw1
  have hb1 : bounded (P1++S) := by
    rw [← hX1]
    exact h1.2.1
  have ht2 := odd_step P1 S ([9,9]++Q 2)
    (C 1) 5 h1.1 hb1 hw1 RootTwoGate.bad2 hc1.2
  obtain ⟨S,hS,P2,hX2⟩ := ht2
  have hc2 := RootTwoGate.check2 S hS
  have hw2 := original_even_window 2 (C 2) (Q 2) (Q 3)
    (Or.inr rfl) h2.1 h2.2
  rw [hX2] at hw2
  have hb2 : bounded (P2++S) := by
    rw [← hX2]
    exact h2.2.1
  have ht3 := even_step P2 S ([9,9]++Q 3)
    (C 2) 1 0 (9*C 2) 2 h2.1 hb2 hc2.1
    (by simpa only [Nat.zero_add,ite_false] using hw2) RootTwoGate.bad3 hc2.2
  obtain ⟨S,hS,_,_⟩ := ht3
  exact False.elim (List.not_mem_nil hS)

/-- In particular, the root penultimate coefficient cannot be neutral9. -/
theorem returning_neutral_root_penultimate_not_nine (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (P : List Nat) (a : Nat) : Q 0≠P++[9,a] := by
  intro he
  have hh := returning_neutral_root_penultimate_options C Q h P 9 a he
  omega

/-- The exact six-clause five-bit representation of the two allowed values.
This is an alphabet identity, separate from any particular SAT literal map. -/
def rootPenultimateBits (x : Nat) : Bool :=
  let b := fun i => decide (x/2^i%2=1)
  (!b 4) && (!b 2) && ((!b 1) || b 3) &&
    (b 1 || (!b 3)) && (b 0 || b 1) && ((!b 0) || (!b 1))

theorem root_penultimate_bits_exact :
    ∀ x : Fin 32, rootPenultimateBits x.val=true ↔ x.val=1 ∨ x.val=10 := by
  decide +kernel

#print axioms returning_neutral_root_penultimate_options
#print axioms returning_neutral_root_penultimate_not_nine
#print axioms root_penultimate_bits_exact
end NeutralNineCap
