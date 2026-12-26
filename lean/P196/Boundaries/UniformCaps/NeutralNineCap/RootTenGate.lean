import P196.Boundaries.UniformCaps.NeutralNineCap.Charge
import P196.Boundaries.Seam228.RootSuffixCarry.RootTenGate

/-! A neutral-frame adapter of the existing five-edge RootTenGate result.
All five finite tail certificates are imported unchanged. The new work only
supplies the actual neutral-cap windows and their actual prefix carries.
-/
namespace NeutralNineCap

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge N76RootSuffixObstruction N76RootSuffixCarry

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem opening_even_window (t c : Nat) (R Z : List Nat)
    (ht : t=0 ∨ t=2 ∨ t=4) (hc : c≤1)
    (ha : Accept (rightFrame (tableFrame t) c (9*c) 9)
      ([9,9]++R) ([9,9]++Z)) :
    window ([9,9]++R) c (if t=4 then 0 else 1)
      [(if t=4 then 4 else 0)+exitCarry ([9,9]++R) c] [9*c] [] =
      ([9,9]++Z)++[if t=2 then 2 else 5] := by
  have hb := exit_bound ([9,9]++R) c hc ha.1
  have he : exitCarry ([9,9]++R) c=0 ∨ exitCarry ([9,9]++R) c=1 := by omega
  rcases ht with rfl|rfl|rfl <;> rcases he with he|he
  all_goals
    simp only [List.cons_append,List.nil_append] at he
    simpa [frameWindow,rightFrame,frame0_eq,frame2_eq,frame4_eq,f0,f2,f4,he]
      using ha.2.2.1

private theorem opening_odd_window (t c : Nat) (R Z : List Nat)
    (ht : t=1 ∨ t=3) (hc : c≤1)
    (ha : Accept (rightFrame (tableFrame t) c (9*c) 9)
      ([9,9]++R) ([9,9]++Z)) :
    window ([9,9]++R) c 0
      [(if t=1 then 5 else 2)+exitCarry ([9,9]++R) c] []
      [if t=1 then 5 else 2] =
      ([9,9]++Z)++[2*(if t=1 then 5 else 2)] := by
  have hb := exit_bound ([9,9]++R) c hc ha.1
  have he : exitCarry ([9,9]++R) c=0 ∨ exitCarry ([9,9]++R) c=1 := by omega
  rcases ht with rfl|rfl <;> rcases he with he|he
  all_goals
    simp only [List.cons_append,List.nil_append] at he
    simpa [frameWindow,rightFrame,frame1_eq,frame3_eq,f1,f3,he] using ha.2.2.1

/-- Reuse the existing RootTenGate classification for the same complete
opening cap rows, with arbitrary actual binary neutral inlets C0 through C4.
This needs neither constant width nor a modular-charge hypothesis. -/
theorem returning_neutral_root_ten_options (C : Nat → Nat)
    (Q : Nat → List Nat) (h : ReturningNeutralRightCap C Q)
    (P : List Nat) (a : Nat) (hroot : Q 0=P++[a,10,4]) :
    a ∈ [1,3,5,10,12,14] := by
  by_cases hg : a ∈ [1,3,5,10,12,14]
  · exact hg
  apply False.elim
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have hab : a≤18 := h0.2.1 a (by simp [hroot])
  let af : Fin 19 := ⟨a,by omega⟩
  have hw0 := opening_even_window 0 (C 0) (Q 0) (Q 1)
    (Or.inl rfl) h0.1 h0.2
  have hp0 : ([9,9]++Q 0)=([9,9]++P)++[a,10,4] := by
    rw [hroot,List.append_assoc]
  rw [hp0] at hw0
  have hb0 : bounded (([9,9]++P)++[a,10,4]) := by
    rw [←hp0]
    exact h0.2.1
  have ht1 := even_step ([9,9]++P) [a,10,4] ([9,9]++Q 1)
    (C 0) 1 0 (9*C 0) 5 h0.1 hb0 (by simp)
    (by simpa using hw0) RootTenGate.bad1 (fun c => RootTenGate.check0 af c hg)
  obtain ⟨S,hS,P1,hX1⟩ := ht1
  have hc1 := RootTenGate.check1 S hS
  have hw1 := opening_odd_window 1 (C 1) (Q 1) (Q 2)
    (Or.inl rfl) h1.1 h1.2
  rw [hX1] at hw1
  have hb1 : bounded (P1++S) := by
    rw [←hX1]
    exact h1.2.1
  have ht2 := odd_step P1 S ([9,9]++Q 2) (C 1) 5 h1.1 hb1
    (by simpa using hw1) RootTenGate.bad2 hc1.2
  obtain ⟨S,hS,P2,hX2⟩ := ht2
  have hc2 := RootTenGate.check2 S hS
  have hw2 := opening_even_window 2 (C 2) (Q 2) (Q 3)
    (Or.inr (Or.inl rfl)) h2.1 h2.2
  rw [hX2] at hw2
  have hb2 : bounded (P2++S) := by
    rw [←hX2]
    exact h2.2.1
  have ht3 := even_step P2 S ([9,9]++Q 3) (C 2) 1 0 (9*C 2) 2
    h2.1 hb2 hc2.1 (by simpa using hw2) RootTenGate.bad3 hc2.2
  obtain ⟨S,hS,P3,hX3⟩ := ht3
  have hc3 := RootTenGate.check3 S hS
  have hw3 := opening_odd_window 3 (C 3) (Q 3) (Q 4)
    (Or.inr rfl) h3.1 h3.2
  rw [hX3] at hw3
  have hb3 : bounded (P3++S) := by
    rw [←hX3]
    exact h3.2.1
  have ht4 := odd_step P3 S ([9,9]++Q 4) (C 3) 2 h3.1 hb3
    (by simpa using hw3) RootTenGate.bad4 hc3.2
  obtain ⟨S,hS,P4,hX4⟩ := ht4
  have hc4 := RootTenGate.check4 S hS
  have hw4 := opening_even_window 4 (C 4) (Q 4) (Q 5)
    (Or.inr (Or.inr rfl)) h4.1 h4.2
  rw [hX4] at hw4
  have hb4 : bounded (P4++S) := by
    rw [←hX4]
    exact h4.2.1
  have ht5 := even_step P4 S ([9,9]++Q 5) (C 4) 0 4 (9*C 4) 5
    h4.1 hb4 hc4.1 (by simpa using hw4) RootTenGate.bad5 hc4.2
  obtain ⟨S,hS,_,_⟩ := ht5
  exact List.not_mem_nil hS

#print axioms N76RootSuffixCarry.RootTenGate.check0
#print axioms N76RootSuffixCarry.RootTenGate.check1
#print axioms N76RootSuffixCarry.RootTenGate.check2
#print axioms N76RootSuffixCarry.RootTenGate.check3
#print axioms N76RootSuffixCarry.RootTenGate.check4
#print axioms returning_neutral_root_ten_options
end NeutralNineCap
