import P196.N152CarrySeparation.NeutralRunInverse
import P196.N152CarrySeparation.SevenFrameLiteralBridge

/-! Retain the complete neutral-headed aligned word at actual reverse exit0.
This is a word-level application of the accepted neutral_cell relation;
no scalar classifier or census is repeated. SOURCE_ONLY_UNCOMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseTwentyTwoAlignedNineReverseZeroSources

theorem aligned_nine_reverse_zero_sources
    (H A : List Nat) (l : Nat) (hH : bounded H) (hl : l≤1)
    (hHr : exitCarry H.reverse 1=0)
    (hword : aligned H l 1=9::A) :
    aligned H l 1=9::A ∧ exitCarry H.reverse 1=0 ∧
      ∃ x X, H=x::X ∧ bounded X ∧ x≤18 ∧
        A=aligned X ((x+l)/10) 1 ∧
        ((l=0 ∧ x=4 ∧ exitCarry X.reverse 1=1) ∨
         (l=1 ∧ (x=4 ∨ x=9) ∧ exitCarry X.reverse 1=0)) := by
  refine ⟨hword,hHr,?_⟩
  cases H with
  | nil =>
    have hbad : ([] : List Nat)=9::A := by
      simpa only [N152CarrySeparation.NeutralRunInverse.aligned,digits,
        List.reverse_nil,List.zipWith_nil_left] using hword
    exact False.elim (List.noConfusion hbad)
  | cons x X =>
    have hx : x≤18 := hH x List.mem_cons_self
    have hX : bounded X := fun a ha => hH a (List.mem_cons_of_mem x ha)
    let r := exitCarry X.reverse 1
    have hr : r≤1 := exit_bound X.reverse 1 (by decide)
      (fun a ha => hX a (List.mem_reverse.mp ha))
    have hquot : (x+r)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry,r] using hHr
    have hCells : ((x+l)%10+(x+r)%10)::aligned X ((x+l)/10) 1=9::A := by
      simpa only [aligned_cons,r] using hword
    have hHead : (x+l)%10+(x+r)%10=9 := (List.cons.inj hCells).1
    have hTail : A=aligned X ((x+l)/10) 1 := (List.cons.inj hCells).2.symm
    have hlCases : l=0 ∨ l=1 := by omega
    rcases hlCases with hl0|hl1
    · subst l
      have hn := (neutral_cell x 0 r hx (by decide) hr).mp hHead
      rw [hquot] at hn
      have hx4 : x=4 := by
        rcases hn with hHold|hMove
        · exact False.elim ((by unfold canHold; decide : ¬canHold 0) hHold.2.1)
        · exact hMove.1
      have hr1 : r=1 := by omega
      exact ⟨x,X,rfl,hX,hx,hTail,Or.inl ⟨rfl,hx4,hr1⟩⟩
    · subst l
      have hn := (neutral_cell x 1 r hx (by decide) hr).mp hHead
      rw [hquot] at hn
      have hxRows : x=4 ∨ x=9 := by
        rcases hn with hHold|hMove
        · exact Or.inr hHold.1
        · exact Or.inl hMove.1
      have hr0 : r=0 := by
        rcases hxRows with hx4|hx9 <;> omega
      exact ⟨x,X,rfl,hX,hx,hTail,Or.inr ⟨rfl,hxRows,hr0⟩⟩

#print axioms aligned_nine_reverse_zero_sources
end PhaseTwentyTwoAlignedNineReverseZeroSources
end UniformCapLeftTailDynamics
