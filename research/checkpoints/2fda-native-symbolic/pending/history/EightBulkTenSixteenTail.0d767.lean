import Lean.PrivateName
import P196.NeutralNineCap.EightBulkTenOpeningImages
import P196.NeutralNineCap.EightBulkSixteenTail

/-! A ten-penultimate root is followed into its unchanged actual phase1.
The existing phase1 six-corridor and physical phase5 obstruction apply
to that same returned family. No closing edge or root family is replaced. -/
namespace NeutralNineCap.EightBulkTenSixteenTail
open N152CarrySeparation
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

macro "existingTenSixteenActualEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPhaseOneSevenTail
    `NeutralNineCap.EightBulkPhaseOneSevenTail.actual_edge))

/-- This actual phase1 entry is incompatible with the later physical
sixteen obstruction. The full eight-cell collar supplies the predecessor. -/
theorem returning_phase_one_large_six_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P1 : List Nat) (s : Nat) (hs : 6≤s)
    (hsource : word 1++R 1=P1++[s,6,10,1,2,5]) : False := by
  have hcorr := EightBulkSixteenCorridor.phase_one_six_corridor
    k R hk h P1 s hs hsource
  have hs7 : s=7 := hcorr.1
  have h1 : word 1++R 1=P1++[7,6,10,1,2,5] := by
    simpa only [hs7] using hsource
  have hP1ne : P1≠[] := by
    intro hz
    have hl := congrArg List.length h1
    have hb : (word 1).length=8 := by decide
    simp only [hz,List.length_append,List.length_cons,List.length_nil,hb] at hl
    omega
  obtain ⟨Q1,w,hP1⟩ : ∃ Q1 w, P1=Q1++[w] := by
    rcases List.eq_nil_or_concat P1 with hz|⟨Q1,w,hQ1⟩
    · exact False.elim (hP1ne hz)
    · exact ⟨Q1,w,by simpa only [List.concat_eq_append] using hQ1⟩
  have hext : word 1++R 1=Q1++[w,7,6,10,1,2,5] := by
    simpa only [hP1,List.append_assoc,List.singleton_append] using h1
  obtain ⟨_hpairs,P5,h5,hc5⟩ :=
    EightBulkSixteenPredecessors.phase_one_seven_corridor
      k R hk h Q1 w hext
  exact EightBulkSixteenTail.phase_five_double_nine_sixteen_impossible
    0 R P5 h5 hc5
    (fun t _htlo hthi => existingTenSixteenActualEdge k R hk h t
      (Nat.le_trans hthi (by decide : 14≤18)))

/-- The genuine first image of the ten branch has a predecessor at
least six, so the actual phase1 entry theorem applies without any reset. -/
theorem returning_full_not_sixteen_ten_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[16,9,0,1,10,4]) : False := by
  have hPne : P≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    have hb : (word 0).length=8 := by decide
    simp only [hz,List.length_append,List.length_cons,List.length_nil,hb] at hl
    omega
  obtain ⟨Q,a,hP⟩ : ∃ Q a, P=Q++[a] := by
    rcases List.eq_nil_or_concat P with hz|⟨Q,a,hQ⟩
    · exact False.elim (hPne hz)
    · exact ⟨Q,a,by simpa only [List.concat_eq_append] using hQ⟩
  have hr : word 0++R 0=Q++[a,10+6,9,0,1,10,4] := by
    simpa only [hP,Nat.reduceAdd,List.append_assoc,List.singleton_append] using hroot
  obtain ⟨P1,h1⟩ :=
    EightBulkTenOpeningImages.returning_ten_first_pair
      k R hk h Q a 6 (by decide) hr
  exact returning_phase_one_large_six_impossible k R hk h P1
    (6+(a+exitCarry Q 1)/10+(a+1)%10) (by omega) h1

/-- The free-cap version keeps the complete physical collar in its prefix. -/
theorem returning_cap_not_sixteen_ten_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[16,9,0,1,10,4]) : False := by
  apply returning_full_not_sixteen_ten_tail k R hk h (word 0++P)
  simpa only [hroot,List.append_assoc]

end NeutralNineCap.EightBulkTenSixteenTail
#print axioms NeutralNineCap.EightBulkTenSixteenTail.returning_phase_one_large_six_impossible
#print axioms NeutralNineCap.EightBulkTenSixteenTail.returning_full_not_sixteen_ten_tail
#print axioms NeutralNineCap.EightBulkTenSixteenTail.returning_cap_not_sixteen_ten_tail
