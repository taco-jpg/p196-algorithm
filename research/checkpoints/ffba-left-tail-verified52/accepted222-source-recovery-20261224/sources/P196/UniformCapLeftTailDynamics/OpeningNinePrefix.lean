import P196.UniformCapLeftTailDynamics.ShiftedPrefixCarryLifts
import P196.UniformCapGluing.Core

/-! One complete actual opening edge exposes the entire low-inlet-one
prefix. The physical pad keeps its actual reverse exit. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open ShiftedZeroPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem phase0_high_nine_prefix_identity (P Q : List Nat)
    (hin : exitCarry P 1=1)
    (h : Accept (leftFrame (tableFrame 0) 0 2 4)
      (P++[9,0,6,6,2,2,2]) (Q++[4,4])) :
    Q=wordOne P (3+exitCarry P.reverse 0)++[10,6,12,8] := by
  let c := exitCarry P.reverse 0
  have hP : ∀ x∈P, x≤18 := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hPr : ∀ x∈P.reverse, x≤18 := by
    simpa only [List.mem_reverse] using hP
  have hc : c≤1 := exit_bound P.reverse 0 (by decide) hPr
  have hexit : exitCarry (P++[9,0,6,6,2,2,2]).reverse 0=c := by
    simp [List.reverse_append,exit_append,exitCarry,c]
  have hl : (tableFrame 0).lowIn=1 := rfl
  have hR : (tableFrame 0).highRight0=[] := rfl
  have hTL : (tableFrame 0).targetLeft=[] := rfl
  have hTR : (tableFrame 0).targetRight.length=1 := rfl
  let A := if exitCarry (P++[9,0,6,6,2,2,2]).reverse 0=0 then
    (tableFrame 0).highLeft0 else (tableFrame 0).highLeft1
  have hA : A=[3+c] := by
    dsimp only [A]
    rw [hexit]
    change (if c=0 then [3] else [4])=[3+c]
    rcases (show c=0 ∨ c=1 by omega) with he|he <;> rw [he] <;> rfl
  have hlo : digits (P++[9,0,6,6,2,2,2]) 1 =
      digits P 1++[0,1,6,6,2,2,2] := by
    simp [digits_append,hin,digits]
  have hhi : (digits (P++[9,0,6,6,2,2,2]).reverse 0).reverse =
      (digits P.reverse 0).reverse++[9,0,6,6,2,2,2] := by
    simp [List.reverse_append,digits]
  have hw : window (P++[9,0,6,6,2,2,2]) 1 0 [2] A [] =
      (Q++[4,4])++[4] := by
    simpa only [A,frameWindow,leftFrame,hl,hR,hTL,hTR,List.length_nil,
      List.replicate_succ,List.replicate_zero,ite_self,List.nil_append] using h.2.2.1
  rw [hA] at hw
  have hlen : (digits P 1++[0]).length =
      ((3+c)::(digits P.reverse 0).reverse).length := by
    simp [digits_length]
  have hj := List.zipWith_append (f := fun a b : Nat => a+b)
    (l₁' := [1,6,6,2,2,2,2]) (l₂' := [9,0,6,6,2,2,2]) hlen
  have hraw : window (P++[9,0,6,6,2,2,2]) 1 0 [2] [3+c] [] =
      wordOne P (3+c)++[10,6,12,8,4,4,4] := by
    unfold window
    rw [hlo,hhi]
    simpa only [wordOne,List.append_assoc,List.cons_append,List.nil_append,
      List.append_nil,List.singleton_append,List.zipWith_cons_cons,
      List.zipWith_nil_left,Nat.reduceAdd] using hj
  have he : (wordOne P (3+c)++[10,6,12,8])++[4,4,4] =
      Q++[4,4,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      hraw.symm.trans hw
  exact (List.append_cancel_right he).symm

/-- Target boundedness is explicit; an actual returning application obtains
it from the next source guard, not from the first edge's prefix guard. -/
theorem phase0_high_nine_prefix_zero (P R : List Nat)
    (hin : exitCarry P 1=1) (hR : ∀ x∈R, x≤18)
    (h : Accept (leftFrame (tableFrame 0) 0 2 4)
      (P++[9,0,6,6,2,2,2]) ((R++[6,12,8])++[4,4])) :
    exitCarry R.dropLast 1=0 := by
  let W := wordOne P (3+exitCarry P.reverse 0)
  have hi := phase0_high_nine_prefix_identity P (R++[6,12,8]) hin h
  change R++[6,12,8]=W++[10,6,12,8] at hi
  have hi' : R++[6,12,8]=(W++[10])++[6,12,8] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hi
  have he : R=W++[10] := List.append_cancel_right hi'
  have hP : ∀ x∈P, x≤18 := by
    intro x hx
    exact h.1 x (List.mem_append_left _ hx)
  have hW : ∀ x∈wordOne P (3+exitCarry P.reverse 0), x≤18 := by
    intro x hx
    exact hR x (by rw [he]; exact List.mem_append_left _ hx)
  have hz := one_inlet_source_one_target_zero P hP hin hW
  rw [he]
  simpa [W,List.dropLast_append_cons] using hz

#print axioms phase0_high_nine_prefix_identity
#print axioms phase0_high_nine_prefix_zero
end UniformCapLeftTailDynamics
