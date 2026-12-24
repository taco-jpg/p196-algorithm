import P196.NeutralNineCap.EightBulkAfterSecondCrop
import P196.NeutralNineCap.EightBulkOuterCrops

/-! Invert the post-second-crop physical right-tail restriction through
the already checked actual phase15 crop. Both source and target carries
remain attached to their displayed full-row prefixes. The cap can have
any width, and no full return or extra bulk-copy premise is substituted
for the four actual edges.
-/
namespace NeutralNineCap.EightBulkSecondCropPredecessor

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

/-- The checked phase15 crop supplies terminal10 in the free cap.
The preceding coefficient is a full-row coefficient, which may still
belong to the bulk when the cap is very short. The9 branch retains the
actual carry into that same preceding coefficient at phase16. -/
theorem second_crop_full_tail (r : Nat) (R15 R16 R17 R18 R19 : List Nat)
    (h15 : Accept (rightFrameAtCut r 15) (wordAt r 15++R15) (wordAt r 16++R16))
    (h16 : Accept (rightFrameAtCut r 16) (wordAt r 16++R16) (wordAt r 17++R17))
    (h17 : Accept (rightFrameAtCut r 17) (wordAt r 17++R17) (wordAt r 18++R18))
    (h18 : Accept (rightFrameAtCut r 18) (wordAt r 18++R18) (wordAt r 19++R19)) :
    ∃ P x, wordAt r 16++R16=P++[x,10] ∧ x∈[4,9,13] ∧
      (x=9 → exitCarry P (lowInAt r 16)=0) := by
  obtain ⟨_,_,⟨Q,hQ⟩,_⟩ := EightBulkOuterCrops.crop15_rule r R15 R16 R17 h15 h16
  have hn : wordAt r 16++Q≠[] := by
    intro hh
    have hl := congrArg List.length hh
    simp only [List.length_append,wordAt_length,List.length_nil] at hl
    omega
  rcases List.eq_nil_or_concat (wordAt r 16++Q) with hz|⟨P,x,hP⟩
  · exact False.elim (hn hz)
  · rw [List.concat_eq_append] at hP
    have hx : wordAt r 16++R16=P++[x,10] := by
      rw [hQ,←List.append_assoc,hP]
      simp only [List.append_assoc,List.singleton_append]
    refine ⟨P,x,hx,?_⟩
    apply EightBulkAfterSecondCrop.phase16_penultimate r P x
      (wordAt r 17++R17) (wordAt r 18++R18) (wordAt r 19++R19) _ h17 h18
    rw [←hx]
    exact h16

/-- All three possible terminal-source/value-carry pairs before the
second moving crop. The carry is the actual exit of the same prefix P;
it is not an independent binary choice. -/
theorem second_crop_source_terminal (r : Nat)
    (R15 R16 R17 R18 R19 P : List Nat) (a : Nat)
    (hroot : wordAt r 15++R15=P++[a])
    (h15 : Accept (rightFrameAtCut r 15) (wordAt r 15++R15) (wordAt r 16++R16))
    (h16 : Accept (rightFrameAtCut r 16) (wordAt r 16++R16) (wordAt r 17++R17))
    (h17 : Accept (rightFrameAtCut r 17) (wordAt r 17++R17) (wordAt r 18++R18))
    (h18 : Accept (rightFrameAtCut r 18) (wordAt r 18++R18) (wordAt r 19++R19)) :
    (a=2 ∧ exitCarry P (lowInAt r 15)=0) ∨
    (a=4 ∧ exitCarry P (lowInAt r 15)=1) ∨
    (a=6 ∧ exitCarry P (lowInAt r 15)=1) := by
  let d := exitCarry P (lowInAt r 15)
  have hd : d≤1 := by
    apply exit_bound P (lowInAt r 15) (lowInAt_le r 15)
    intro x hx
    apply h15.1 x
    rw [hroot]
    exact List.mem_append_left [a] hx
  have ho := EightBulkOuterCrops.crop15_rule r R15 R16 R17 h15 h16
  have hz : (a+d)/10=0 := by
    have he := ho.1
    rw [hroot] at he
    simpa only [exit_append,exitCarry,d] using he
  have had : a+d<10 := by omega
  have ha : a<10 := by omega
  obtain ⟨Q,x,hQ,hx,_⟩ := second_crop_full_tail r R15 R16 R17 R18 R19 h15 h16 h17 h18
  have hc := ho.2.2.2
  rw [hroot,aligned_append,hQ] at hc
  change (NeutralRunInverse.aligned P (lowInAt r 15) (a/10)++[(a+d)%10+a%10])++[10]=
    [vPrevAt r 15]++(Q++[x,10]) at hc
  have hy0 : (a+d)%10+a%10=2*a+d := by
    rw [Nat.mod_eq_of_lt had,Nat.mod_eq_of_lt ha]
    omega
  rw [hy0] at hc
  have hc' : (NeutralRunInverse.aligned P (lowInAt r 15) (a/10)++[2*a+d])++[10]=
      (([vPrevAt r 15]++Q)++[x])++[10] := by
    simpa only [List.append_assoc,List.singleton_append] using hc
  have hl := congrArg (fun L : List Nat => L.getLastD 0)
    (List.append_cancel_right hc')
  have hy : 2*a+d=x := by simpa only [List.getLastD_concat] using hl
  change (a=2 ∧ d=0) ∨ (a=4 ∧ d=1) ∨ (a=6 ∧ d=1)
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with hx|hx|hx <;> omega

#print axioms second_crop_full_tail
#print axioms second_crop_source_terminal
end NeutralNineCap.EightBulkSecondCropPredecessor
