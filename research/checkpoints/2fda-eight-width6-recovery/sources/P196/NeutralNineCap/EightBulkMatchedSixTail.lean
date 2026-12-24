import P196.NeutralNineCap.EightBulkTailCorollaries
import P196.NeutralNineCap.EightBulkRootCharge
import P196.N228RootSuffixCarry.RootFourGate

/-! Reuse the old RootFourGate suffix certificates through the complete
OpeningWindows interface, then combine the actual eight-band return with
its checked root charge and the stronger seven-tail route. The old fixed-inlet
literal Accept wrappers are not transferred to synthetic right frames.
No finite tail table, root enumeration, or transition scan is reproduced.
-/
namespace NeutralNineCap.EightBulkMatchedSixTail

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry
open N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
open Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- The original finite suffix certificate depends on the actual first
prefix carry, followed by six independent actual prefix carries. This
window adapter keeps those dependencies and all complete source rows. -/
theorem opening_five_tail_gate (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (P : List Nat) (a : Nat)
    (hroot : X 0=P++[a,0,1,1,4]) : a=9 ∧ exitCarry P (C 0)=1 := by
  by_cases hg : a=9 ∧ exitCarry P (C 0)=1
  · exact hg
  apply False.elim
  have hb0 : bounded (P++[a,0,1,1,4]) := by
    rw [←hroot]
    exact h.source_bounded 0 (by decide)
  have ha : a≤18 := hb0 a (by simp)
  have hc : exitCarry P (C 0)≤1 := exit_bound P (C 0)
    (h.low_binary 0 (by decide))
    (fun x hx => hb0 x (List.mem_append_left [a,0,1,1,4] hx))
  have hw0 := h.window0
  rw [hroot] at hw0
  obtain ⟨W,hW⟩ := even_window_split P [0,1,1,4] a (C 0) 1 0 (J 0)
  have he : W++evenTail [a,0,1,1,4] (exitCarry P (C 0)) 1 0=X 1++[5] :=
    hW.symm.trans (by simpa only [Nat.zero_add] using hw0)
  have ht1 := suffix_conclude W _ (X 1) RootFourGate.bad1 5 he
    (RootFourGate.check0 ⟨a,by omega⟩ ⟨exitCarry P (C 0),by omega⟩ hg)
  obtain ⟨S,hS,P1,hX1⟩ := ht1
  have hc1 := RootFourGate.check1 S hS
  have hw1 := h.window1
  rw [hX1] at hw1
  have hb1 : bounded (P1++S) := by
    rw [←hX1]
    exact h.source_bounded 1 (by decide)
  have ht2 := odd_step P1 S (X 2) (C 1) 5
    (h.low_binary 1 (by decide)) hb1 (by simpa using hw1) RootFourGate.bad2 hc1.2
  obtain ⟨S,hS,P2,hX2⟩ := ht2
  have hc2 := RootFourGate.check2 S hS
  have hw2 := h.window2
  rw [hX2] at hw2
  have hb2 : bounded (P2++S) := by
    rw [←hX2]
    exact h.source_bounded 2 (by decide)
  have ht3 := even_step P2 S (X 3) (C 2) 1 0 (J 2) 2
    (h.low_binary 2 (by decide)) hb2 hc2.1 (by simpa using hw2) RootFourGate.bad3 hc2.2
  obtain ⟨S,hS,P3,hX3⟩ := ht3
  have hc3 := RootFourGate.check3 S hS
  have hw3 := h.window3
  rw [hX3] at hw3
  have hb3 : bounded (P3++S) := by
    rw [←hX3]
    exact h.source_bounded 3 (by decide)
  have ht4 := odd_step P3 S (X 4) (C 3) 2
    (h.low_binary 3 (by decide)) hb3 (by simpa using hw3) RootFourGate.bad4 hc3.2
  obtain ⟨S,hS,P4,hX4⟩ := ht4
  have hc4 := RootFourGate.check4 S hS
  have hw4 := h.window4
  rw [hX4] at hw4
  have hb4 : bounded (P4++S) := by
    rw [←hX4]
    exact h.source_bounded 4 (by decide)
  have ht5 := even_step P4 S (X 5) (C 4) 0 4 (J 4) 5
    (h.low_binary 4 (by decide)) hb4 hc4.1 (by simpa using hw4) RootFourGate.bad5 hc4.2
  obtain ⟨S,hS,P5,hX5⟩ := ht5
  have hc5 := RootFourGate.check5 S hS
  have hw5 := h.window5
  rw [hX5] at hw5
  have hb5 : bounded (P5++S) := by
    rw [←hX5]
    exact h.source_bounded 5 (by decide)
  have ht6 := odd_step P5 S (X 6) (C 5) 5
    (h.low_binary 5 (by decide)) hb5 (by simpa using hw5) RootFourGate.bad6 hc5.2
  obtain ⟨S,hS,P6,hX6⟩ := ht6
  have hc6 := RootFourGate.check6 S hS
  have hw6 := h.window6
  rw [hX6] at hw6
  have hb6 : bounded (P6++S) := by
    rw [←hX6]
    exact h.source_bounded 6 (by decide)
  have ht7 := even_step P6 S (X 7) (C 6) 1 0 (J 6) 5
    (h.low_binary 6 (by decide)) hb6 hc6.1 (by simpa using hw6) RootFourGate.bad7 hc6.2
  obtain ⟨S,hS,_,_⟩ := ht7
  exact List.not_mem_nil hS

/-- This is an actual eight-band right-frame adapter. The genuine return
is retained, and the prefix includes the entire known eight-cell collar. -/
theorem returning_full_five_tail_gate (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat) (hroot : word 0++R 0=P++[a,0,1,1,4]) :
    a=9 ∧ exitCarry P 1=1 := by
  exact opening_five_tail_gate (fun t => word t++R t)
    (fun t => if t%2=0 then 1 else 0) (fun _ => 9)
    (existingSevenTailOpeningWindows k R hk h) P a hroot

/-- Any number of matched whole bulk words followed by two arbitrary
coefficients and0,1,1,4 is impossible. The old five-tail gate forces the
second coefficient9; the true closing-edge charge then forces the first
coefficient10. The checked eleven-edge obstruction finishes the proof. -/
theorem no_returning_copies_zero_one_one_four (k n : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (b c : Nat)
    (hroot : R 0=copies (word 0) n++[b,c,0,1,1,4]) : False := by
  have hc9 := (returning_full_five_tail_gate k R hk h
    (word 0++copies (word 0) n++[b]) c (by
      simpa only [hroot,List.append_assoc,List.cons_append,List.nil_append])).1
  subst c
  have h0 := h 0 (by omega)
  have hb : b≤18 := by
    apply h0.1 b
    apply List.mem_append_right
    rw [hroot]
    simp
  have hp : paritySign (copies (word 0) n).length=1 :=
    sign_copies_even (word 0) (by decide) n
  have hrp : paritySign (R 0).length=1 := by
    rw [hroot,List.length_append,paritySign_add,hp]
    rfl
  have hc := EightBulkRootCharge.returning_right_cap_root_charge k R hk h
  have hc8 : alternatingSum (R 0)%11=8 := by
    rw [hrp] at hc
    omega
  have hA : alternatingSum (word 0)= -22 := by decide
  have hcopies : alternatingSum (copies (word 0) n)=(n:Int)*(-22) := by
    simpa only [hA] using alternating_copies_even (word 0) (by decide) n
  rw [hroot,alternatingSum_append,hcopies,hp] at hc8
  simp only [alternatingSum,Int.one_mul,Int.sub_zero] at hc8
  have hb10 : b=10 := by omega
  apply EightBulkTailCorollaries.no_returning_copies_six_tail k n R hk h
  simpa only [hb10] using hroot

#print axioms opening_five_tail_gate
#print axioms returning_full_five_tail_gate
#print axioms no_returning_copies_zero_one_one_four
end NeutralNineCap.EightBulkMatchedSixTail
