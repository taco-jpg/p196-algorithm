import Lean.PrivateName
import P196.NeutralNineCap.EightBulkTenCorridor
import P196.NeutralNineCap.EightBulkTenPredecessors

/-! Refine the existing seven-value predecessor alphabet using the actual
phase1 and phase3 prefix carries forced by the longer corridor.
All digit formulas are reused; no finite certificate is regenerated. -/
namespace NeutralNineCap.EightBulkTenRefinedPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingTenRefinedOddOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTenPredecessors
    `NeutralNineCap.EightBulkTenPredecessors.odd_one))
macro "existingTenRefinedEvenTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTenPredecessors
    `NeutralNineCap.EightBulkTenPredecessors.even_two))

theorem returning_full_ten_predecessor_eight_seventeen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : word 0++R 0=P++[a,10,9,0,1,1,4]) : a=8 ∨ a=17 := by
  have haOld := EightBulkTenPredecessors.returning_full_ten_predecessor_options
    k R hk h P a hroot
  have hroot6 : word 0++R 0=(P++[a])++[10,9,0,1,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨Q1,Q3,_,hQ1,hcQ1,hQ3,hcQ3,_,_⟩ :=
    EightBulkTenCorridor.returning_full_ten_corridor k R hk h (P++[a]) hroot6
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 0=P++[a,10,9,0,1,1,4] at hroot
  have ha : a≤18 := hW.source_bounded 0 (by decide) a (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := exit_bound P (C 0) (hW.low_binary 0 (by decide)) (by
    intro b hb
    apply hW.source_bounded 0 (by decide) b
    rw [hroot]
    exact List.mem_append_left [a,10,9,0,1,1,4] hb)
  let s := (a+c0)/10+(a+1)%10
  have hs : s≤10 := by dsimp only [s]; omega
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨V1,hV1⟩ := even_window_split P [10,9,0,1,1,4] a (C 0) 1 0 9
  have h1 : X 1=V1++[s,0,10,1,2,5] := by
    have he := hV1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change V1++evenTail [a,10,9,0,1,1,4] c0 1 0=X 1++[5] at he
    have hf := existingTenPrefixFirstPair a 0 c0 ha (by decide) hc0
    simp only [Nat.add_zero,Nat.zero_add] at hf
    rw [hf] at he
    have hh : (V1++[s,0,10,1,2,5])++[5]=X 1++[5] := by
      simpa only [s,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry V1 (C 1)
  have hc1 : c1≤1 := exit_bound V1 (C 1) (hW.low_binary 1 (by decide)) (by
    intro b hb
    apply hW.source_bounded 1 (by decide) b
    rw [h1]
    exact List.mem_append_left [s,0,10,1,2,5] hb)
  have hprefix1 : Q1=V1++[s] := by
    have hh : Q1++[0,10,1,2,5]=(V1++[s])++[0,10,1,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right hh
  have hcarry1 : (s+c1)/10=1 := by
    rw [hprefix1,exit_append] at hcQ1
    simpa only [exitCarry,c1,C] using hcQ1
  have hs9 : 9≤s := by omega
  have haOptions : a=8 ∨ a=17 ∨ a=18 := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at haOld
    dsimp only [s] at hs9
    rcases haOld with h3|h7|h8|h12|h16|h17|h18
    · rw [h3] at hs9
      have hd : (3+c0)/10=0 := Nat.div_eq_of_lt (by omega)
      omega
    · rw [h7] at hs9
      have hd : (7+c0)/10=0 := Nat.div_eq_of_lt (by omega)
      omega
    · exact Or.inl h8
    · rw [h12] at hs9
      have hd : (12+c0)/10=1 := by omega
      omega
    · rw [h16] at hs9
      have hd : (16+c0)/10=1 := by omega
      omega
    · exact Or.inr (Or.inl h17)
    · exact Or.inr (Or.inr h18)
  rcases haOptions with ha8|ha17|ha18
  · exact Or.inl ha8
  · exact Or.inr ha17
  · apply False.elim
    have hd0 : (a+c0)/10=1 := by omega
    have hs10 : s=10 := by
      dsimp only [s]
      rw [hd0,ha18] <;> rfl
    have h1' : X 1=V1++[10,0,10,1,2,5] := by
      simpa only [hs10] using h1
    have hd1 : (10+c1)/10=1 := by omega
    have hm1 : (10+c1)%10=c1 := by omega
    have hw1 := hW.window1
    rw [h1'] at hw1
    obtain ⟨V2,hV2⟩ := odd_window_split V1 [10,0,10,1,2,5] (C 1) 5
    have h2 : X 2=V2++[c1,2,0,3,4,10] := by
      have he := hV2.symm.trans hw1
      change V2++oddTail [10,0,10,1,2,5] c1 5=X 2++[10] at he
      have hf : oddTail [10,0,10,1,2,5] c1 5=[c1,2,0,3,4,10,10] := by
        simpa only [hd1,hm1,Nat.reduceMod,Nat.reduceAdd,Nat.add_zero] using
          existingTenRefinedOddOne 10 c1 (by omega)
      rw [hf] at he
      have hh : (V2++[c1,2,0,3,4,10])++[10]=X 2++[10] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    let c2 := exitCarry V2 (C 2)
    have hc2 : c2≤1 := exit_bound V2 (C 2) (hW.low_binary 2 (by decide)) (by
      intro b hb
      apply hW.source_bounded 2 (by decide) b
      rw [h2]
      exact List.mem_append_left [c1,2,0,3,4,10] hb)
    have hm2 : c1%10=c1 := Nat.mod_eq_of_lt (by omega)
    have hd2 : (c1+c2)/10=0 := Nat.div_eq_of_lt (by omega)
    have hw2 := hW.window2
    rw [h2] at hw2
    obtain ⟨V3,hV3⟩ := even_window_split V2 [2,0,3,4,10] c1 (C 2) 1 0 9
    have h3 : X 3=V3++[c1+2,2,3,7,5] := by
      have he := hV3.symm.trans (by simpa only [Nat.zero_add] using hw2)
      change V3++evenTail [c1,2,0,3,4,10] c2 1 0=X 3++[2] at he
      have hf : evenTail [c1,2,0,3,4,10] c2 1 0=[c1+2,2,3,7,5,2] := by
        simpa only [hm2,hd2,Nat.reduceAdd,Nat.add_zero] using
          existingTenRefinedEvenTwo c1 1 c2 (by omega) (by decide) hc2
      rw [hf] at he
      have hh : (V3++[c1+2,2,3,7,5])++[2]=X 3++[2] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    let c3 := exitCarry V3 (C 3)
    have hc3 : c3≤1 := exit_bound V3 (C 3) (hW.low_binary 3 (by decide)) (by
      intro b hb
      apply hW.source_bounded 3 (by decide) b
      rw [h3]
      exact List.mem_append_left [c1+2,2,3,7,5] hb)
    have hprefix3 : Q3=V3++[c1+2] := by
      have hh : Q3++[2,3,7,5]=(V3++[c1+2])++[2,3,7,5] := by
        simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
      exact List.append_cancel_right hh
    have hcfalse : (c1+2+c3)/10=1 := by
      rw [hprefix3,exit_append] at hcQ3
      simpa only [exitCarry,c3,C] using hcQ3
    have hd3 : (c1+2+c3)/10=0 := Nat.div_eq_of_lt (by omega)
    omega

/-- The complete bulk remains part of the unspecified full prefix. -/
theorem returning_cap_ten_predecessor_eight_seventeen
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat) (hroot : R 0=P++[a,10,9,0,1,1,4]) :
    a=8 ∨ a=17 := by
  apply returning_full_ten_predecessor_eight_seventeen k R hk h (word 0++P) a
  rw [hroot,List.append_assoc]

#print axioms returning_full_ten_predecessor_eight_seventeen
#print axioms returning_cap_ten_predecessor_eight_seventeen
end NeutralNineCap.EightBulkTenRefinedPredecessors
