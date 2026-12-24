import P196.NeutralNineCap.EightBulkSmallCapRun
import P196.NeutralNineCap.EightBulkWidth

/-! Extend the existing exact successor to every physical phase using
the checked all-cut geometry and width transport. The selected row and
complete Boolean acceptance predicate are unchanged. No phase table or
normalization rule is added.
-/
namespace NeutralNineCap.EightBulkSmallCaps

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkMass

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem accepted_cap_length_all (t : Nat) (R Z : List Nat)
    (ha : Accept (rightFrameAt t) (word t++R)
      (word (EightBulkRotation.next t)++Z)) : Z.length=R.length := by
  have hf : rightFrameAtCut 0 t=rightFrameAt t := by
    simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
      using right_frame_time 0 t
  have hw : wordAt 0 t=word t := by
    simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
      using wordAt_time 0 t
  have hz : wordAt 0 (t+1)=word (EightBulkRotation.next t) := by
    have h : wordAt 0 (t+1)=word (t+1) := by
      simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
        using wordAt_time 0 (t+1)
    exact h.trans (existingEightCutWordNext t).symm
  have hcut : Accept (rightFrameAtCut 0 t)
      (wordAt 0 t++R) (wordAt 0 (t+1)++Z) := by
    simpa only [hf,hw,hz] using ha
  exact EightBulkWidth.accepted_cap_length 0 t R Z hcut

theorem selected_of_accept_all (t : Nat) (R Z : List Nat)
    (ha : Accept (rightFrameAt t) (word t++R)
      (word (EightBulkRotation.next t)++Z)) : selected t R=Z := by
  have hl := accepted_cap_length_all t R Z ha
  unfold selected
  rw [ha.2.2.1,←hl]
  simp only [List.append_assoc]
  rw [←List.append_assoc (rightFrameAt t).targetLeft
    (word (EightBulkRotation.next t)) (Z++(rightFrameAt t).targetRight)]
  rw [←List.length_append]
  simp

theorem step_of_accept_all (t : Nat) (R Z : List Nat)
    (ha : Accept (rightFrameAt t) (word t++R)
      (word (EightBulkRotation.next t)++Z)) : step t R=some Z := by
  have hs := selected_of_accept_all t R Z ha
  have hb := (N76UniformCapGluing.acceptB_iff _ _ _).mpr ha
  simp [step,hs,hb]

private theorem run_segment_of_returning (period : Nat) (R : Nat → List Nat)
    (h : ReturningRightCaps period R) (n t : Nat) (ht : t+n<period) :
    run n t (R t)=some (R (t+n)) := by
  induction n generalizing t with
  | zero => simp only [run,Nat.add_zero]
  | succ n ih =>
      have he := h t (by omega)
      have hm : (t+1)%period=t+1 := Nat.mod_eq_of_lt (by omega)
      rw [hm] at he
      have hs := step_of_accept_all t (R t) (R (t+1)) he
      simp only [run,hs,Option.bind_some,Option.some_bind]
      have hh := ih (t+1) (by omega)
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh

/-- The computed prefix is exactly the actual returned-cap prefix.
The endpoint stays strictly before closure; no intermediate row equality
or shortened temporal period is imposed. -/
theorem run_prefix_of_returning (period : Nat) (R : Nat → List Nat)
    (h : ReturningRightCaps period R) (n : Nat) (hn : n<period) :
    run n 0 (R 0)=some (R n) := by
  simpa only [Nat.zero_add] using run_segment_of_returning period R h n 0
    (by simpa only [Nat.zero_add] using hn)

#print axioms accepted_cap_length_all
#print axioms selected_of_accept_all
#print axioms step_of_accept_all
#print axioms run_prefix_of_returning

end NeutralNineCap.EightBulkSmallCaps
