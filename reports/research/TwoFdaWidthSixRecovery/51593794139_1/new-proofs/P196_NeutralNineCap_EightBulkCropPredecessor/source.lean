import P196.NeutralNineCap.EightBulkAfterCropTail

/-! Invert the checked post-crop right-tail alphabet through the actual
phase7 moving crop. The source prefix, its actual carry, the discarded
left coefficient and all four complete accepted edges are retained.
This uses no finite table, relaxed carry stream or cap enumeration.
-/
namespace NeutralNineCap.EightBulkCropPredecessor

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- The terminal source coefficient before the first crop has four
possible value/carry pairs. The carry belongs to the actual prefix P.
All spatial cuts and arbitrary finite cap rows are covered. -/
theorem first_crop_source_terminal (r : Nat)
    (R7 R8 R9 R10 R11 P : List Nat) (a : Nat)
    (hroot : wordAt r 7++R7=P++[a])
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R7) (wordAt r 8++R8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R8) (wordAt r 9++R9))
    (h9 : Accept (rightFrameAtCut r 9) (wordAt r 9++R9) (wordAt r 10++R10))
    (h10 : Accept (rightFrameAtCut r 10) (wordAt r 10++R10) (wordAt r 11++R11)) :
    (a=0 ∧ exitCarry P (lowInAt r 7)=1) ∨
    (a=2 ∧ exitCarry P (lowInAt r 7)=1) ∨
    (a=5 ∧ exitCarry P (lowInAt r 7)=0) ∨
    (a=7 ∧ exitCarry P (lowInAt r 7)=0) := by
  let d := exitCarry P (lowInAt r 7)
  have hd : d≤1 := by
    apply exit_bound P (lowInAt r 7) (lowInAt_le r 7)
    intro x hx
    apply h7.1 x
    rw [hroot]
    exact List.mem_append_left [a] hx
  have ho := EightBulkOuterTail.first_crop_outer_tail r R7 R8 R9 h7 h8
  have hz : (a+d)/10=0 := by
    have he := ho.1
    rw [hroot] at he
    simpa only [exit_append,exitCarry,d] using he
  have had : a+d<10 := by omega
  have ha : a<10 := by omega
  obtain ⟨Q,x,hQ,hx⟩ :=
    EightBulkAfterCropTail.first_crop_full_tail r R7 R8 R9 R10 R11 h7 h8 h9 h10
  have hc := ho.2.2.2
  rw [hroot,aligned_append,hQ] at hc
  change (aligned P (lowInAt r 7) (a/10)++[(a+d)%10+a%10])++[10]=
    [vPrevAt r 7]++(Q++[x,10]) at hc
  have hy0 : (a+d)%10+a%10=2*a+d := by
    rw [Nat.mod_eq_of_lt had,Nat.mod_eq_of_lt ha]
    omega
  rw [hy0] at hc
  have hc' : (aligned P (lowInAt r 7) (a/10)++[2*a+d])++[10]=
      (([vPrevAt r 7]++Q)++[x])++[10] := by
    simpa only [List.append_assoc,List.singleton_append] using hc
  have hl := congrArg (fun L : List Nat => L.getLastD 0)
    (List.append_cancel_right hc')
  have hy : 2*a+d=x := by simpa only [List.getLastD_concat] using hl
  change (a=0 ∧ d=1) ∨ (a=2 ∧ d=1) ∨ (a=5 ∧ d=0) ∨ (a=7 ∧ d=0)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with hx|hx|hx|hx <;> omega

#print axioms first_crop_source_terminal
end NeutralNineCap.EightBulkCropPredecessor
