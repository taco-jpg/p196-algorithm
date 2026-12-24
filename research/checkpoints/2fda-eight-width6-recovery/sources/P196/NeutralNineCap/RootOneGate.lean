import P196.NeutralNineCap.EightBulkRootOne
import P196.NeutralNineCap.RootSupportRotation

/-! Transfer the checked symbolic one-to-ten suffix identity to the original
neutral-nine right-cap return. The old five finite tail certificates and the
old complete neutral windows are used unchanged. Both actual streams are
rotated together at the three real lap roots; no shorter return is assumed.
-/
namespace NeutralNineCap

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RootSuffixObstruction N76RootSuffixCarry

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

-- Exact references to the already checked physical window adapters.
macro "existingNeutralTenEvenWindow" : term =>
  pure (Lean.mkIdent (Lean.Name.str (Lean.Name.str
    (Lean.Name.num `_private.P196.NeutralNineCap.RootTenGate 0)
    "NeutralNineCap") "opening_even_window"))

macro "existingNeutralTenOddWindow" : term =>
  pure (Lean.mkIdent (Lean.Name.str (Lean.Name.str
    (Lean.Name.num `_private.P196.NeutralNineCap.RootTenGate 0)
    "NeutralNineCap") "opening_odd_window"))

/-- Full-collar version with an arbitrary actual prefix. Each of the five
physical rows keeps its own actual binary inlet and actual prefix carry.
The exceptional coefficient9 is excluded by the existing three-edge result. -/
theorem returning_neutral_full_root_one_options (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (P : List Nat) (a : Nat) (hroot : [9,9]++Q 0=P++[a,1,4]) :
    a∈[1,3,5,10,12,14] := by
  by_cases h9 : a=9
  · subst a
    exact False.elim ((returning_neutral_full_root_not_tail914 C Q h P) hroot)
  by_cases hgood : a∈[1,3,5,10,12,14]
  · exact hgood
  apply False.elim
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have hb0 : bounded (P++[a,1,4]) := by rw [←hroot]; exact h0.2.1
  have hab : a≤18 := hb0 a (by simp)
  let af : Fin 19 := ⟨a,by omega⟩
  have hw0 := existingNeutralTenEvenWindow 0 (C 0) (Q 0) (Q 1)
    (Or.inl rfl) h0.1 h0.2
  rw [hroot] at hw0
  have hc0 : ∀ c : Fin 2, Good RootTenGate.bad1 5
      (evenTail [a,1,4] c.val 1 0) := by
    intro c
    rw [EightBulkRootOne.opening_tail_one_eq_ten a c.val hab (by omega) h9]
    exact RootTenGate.check0 af c hgood
  have ht1 := even_step P [a,1,4] ([9,9]++Q 1)
    (C 0) 1 0 (9*C 0) 5 h0.1 hb0 (by simp)
    (by simpa using hw0) RootTenGate.bad1 hc0
  obtain ⟨S,hS,P1,hX1⟩ := ht1
  have hc1 := RootTenGate.check1 S hS
  have hw1 := existingNeutralTenOddWindow 1 (C 1) (Q 1) (Q 2)
    (Or.inl rfl) h1.1 h1.2
  rw [hX1] at hw1
  have hb1 : bounded (P1++S) := by rw [←hX1]; exact h1.2.1
  have ht2 := odd_step P1 S ([9,9]++Q 2) (C 1) 5 h1.1 hb1
    (by simpa using hw1) RootTenGate.bad2 hc1.2
  obtain ⟨S,hS,P2,hX2⟩ := ht2
  have hc2 := RootTenGate.check2 S hS
  have hw2 := existingNeutralTenEvenWindow 2 (C 2) (Q 2) (Q 3)
    (Or.inr (Or.inl rfl)) h2.1 h2.2
  rw [hX2] at hw2
  have hb2 : bounded (P2++S) := by rw [←hX2]; exact h2.2.1
  have ht3 := even_step P2 S ([9,9]++Q 3) (C 2) 1 0 (9*C 2) 2
    h2.1 hb2 hc2.1 (by simpa using hw2) RootTenGate.bad3 hc2.2
  obtain ⟨S,hS,P3,hX3⟩ := ht3
  have hc3 := RootTenGate.check3 S hS
  have hw3 := existingNeutralTenOddWindow 3 (C 3) (Q 3) (Q 4)
    (Or.inr rfl) h3.1 h3.2
  rw [hX3] at hw3
  have hb3 : bounded (P3++S) := by rw [←hX3]; exact h3.2.1
  have ht4 := odd_step P3 S ([9,9]++Q 4) (C 3) 2 h3.1 hb3
    (by simpa using hw3) RootTenGate.bad4 hc3.2
  obtain ⟨S,hS,P4,hX4⟩ := ht4
  have hc4 := RootTenGate.check4 S hS
  have hw4 := existingNeutralTenEvenWindow 4 (C 4) (Q 4) (Q 5)
    (Or.inr (Or.inr rfl)) h4.1 h4.2
  rw [hX4] at hw4
  have hb4 : bounded (P4++S) := by rw [←hX4]; exact h4.2.1
  have ht5 := even_step P4 S ([9,9]++Q 5) (C 4) 0 4 (9*C 4) 5
    h4.1 hb4 hc4.1 (by simpa using hw4) RootTenGate.bad5 hc4.2
  obtain ⟨S,hS,_,_⟩ := ht5
  exact List.not_mem_nil hS

theorem returning_neutral_root_one_options (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (P : List Nat) (a : Nat) (hroot : Q 0=P++[a,1,4]) :
    a∈[1,3,5,10,12,14] := by
  apply returning_neutral_full_root_one_options C Q h ([9,9]++P) a
  rw [hroot,List.append_assoc]

/-- The entire228-edge return and the same actual inlet stream are shifted
together. The three roots are0,76,152; cap rows are not assumed76-periodic. -/
theorem returning_neutral_lap_root_one_options (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (j : Fin 3) (P : List Nat) (a : Nat)
    (hroot : Q (76*j.val)=P++[a,1,4]) : a∈[1,3,5,10,12,14] := by
  have hj : 76*j.val<228 := by have hj := j.isLt; omega
  have hr := returning_neutral_rotate C Q h (76*j.val) (by omega)
  have hroot' : (fun t => Q ((t+76*j.val)%228)) 0=P++[a,1,4] := by
    simpa only [Nat.zero_add,Nat.mod_eq_of_lt hj] using hroot
  exact returning_neutral_root_one_options _ _ hr P a hroot'

/-- Both actual penultimate branches have the same necessary third-from-last
alphabet at each real lap root. No width or modular-charge premise is added. -/
theorem returning_neutral_lap_root_third_options (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (j : Fin 3) (P : List Nat) (a x : Nat)
    (hroot : Q (76*j.val)=P++[a,x,4]) : a∈[1,3,5,10,12,14] := by
  have hx := returning_neutral_lap_root_penultimate C Q h j (P++[a]) x 4
    (by simpa only [List.append_assoc,List.singleton_append] using hroot)
  rcases hx with rfl|rfl
  · exact returning_neutral_lap_root_one_options C Q h j P a hroot
  · exact returning_neutral_lap_root_ten_options C Q h j P a hroot

/-- A constructor-ready suffix constraint, with terminal4 supplied by the
genuine preceding closing edge at indices227,75,151 respectively. -/
theorem returning_neutral_lap_root_tail_options (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (j : Fin 3) (P : List Nat) (a x b : Nat)
    (hroot : Q (76*j.val)=P++[a,x,b]) :
    a∈[1,3,5,10,12,14] ∧ (x=1 ∨ x=10) ∧ b=4 := by
  have hb := (returning_neutral_lap_root_terminal C Q h j (P++[a,x]) b
    (by simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot)).1
  subst b
  have hx := returning_neutral_lap_root_penultimate C Q h j (P++[a]) x 4
    (by simpa only [List.append_assoc,List.singleton_append] using hroot)
  exact ⟨returning_neutral_lap_root_third_options C Q h j P a x hroot,hx,rfl⟩

#print axioms returning_neutral_full_root_one_options
#print axioms returning_neutral_root_one_options
#print axioms returning_neutral_lap_root_one_options
#print axioms returning_neutral_lap_root_third_options
#print axioms returning_neutral_lap_root_tail_options
end NeutralNineCap
