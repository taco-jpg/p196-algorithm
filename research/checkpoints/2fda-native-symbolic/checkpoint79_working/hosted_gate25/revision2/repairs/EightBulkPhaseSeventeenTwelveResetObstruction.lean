import Lean.PrivateName
import P196.NeutralNineCap.EightBulkAfterSecondCrop
import P196.NeutralNineCap.EightBulkWidth
import P196.N228RootSuffixObstruction.Bridge

/-! A same-prefix obstruction for actual phases16..19. The genuine
predecessor of the phase16 suffix is retained through the next three
windows; no arbitrary carry is substituted for an actual prefix. -/
namespace NeutralNineCap.EightBulkPhaseSeventeenTwelveResetObstruction
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingSeventeenResetWindow16" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window16))
macro "existingSeventeenResetWindow17" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window17))
macro "existingSeventeenResetWindow18" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window18))

private theorem prefix_bound (r t : Nat) (P S X : List Nat)
    (h : Accept (rightFrameAtCut r t) (P++S) X) :
    exitCarry P (lowInAt r t)≤1 :=
  exit_bound P (lowInAt r t) (lowInAt_le r t)
    (fun a ha => h.1 a (List.mem_append_left S ha))

private theorem short_length_impossible (n : Nat) (h : 8+n=4) : False := by omega

private theorem prefix_nonempty (r : Nat) (R P : List Nat)
    (h : wordAt r 16++R=P++[9,2,9,10]) : P≠[] := by
  intro hp
  have he : wordAt r 16++R=[9,2,9,10] := by
    simpa only [hp,List.nil_append] using h
  have hl := congrArg List.length he
  have hbad : 8+R.length=4 := by
    simpa only [List.length_append,wordAt_length,List.length_cons,List.length_nil,
      Nat.reduceAdd] using hl
  exact short_length_impossible R.length hbad

private theorem extended_image16 (a c : Nat) (hq : (a+c)/10=1) :
    evenTail [a,9,2,9,10] c 1 0=[a%10,12,12,0,2] := by
  simp [evenTail,digits,exitCarry,hq]

private theorem remainder_bound (a : Nat) : a%10≤9 := by omega

private theorem nine_carry_select (g c : Nat) (hg : g≤9) (hc : c≤1)
    (h : (g+c)/10=1) : g=9 ∧ c=1 := by omega

private theorem fixed_image17 :
    oddTail [9,12,12,0] 1 2=[0,6,5,1,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry]

private theorem fixed_image18 (c : Nat) (hc : c≤1) :
    evenTail [0,6,5,1] c 0 4=[6,11,6,5] := by
  have hd : c/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd]

private theorem six_cannot_carry (c : Nat) (hc : c≤1)
    (h : (6+c)/10=1) : False := by omega

/-- The displayed phase17 and phase19 carry1 prefixes cannot both occur
after the genuine phase16 [9,2,9,10] carry1 prefix. -/
theorem phase17_twelve_one_prefix_impossible
    (r : Nat) (R : Nat → List Nat) (P16 P17 P19 : List Nat)
    (hrow16 : wordAt r 16++R 16=P16++[9,2,9,10])
    (hone16 : exitCarry P16 (lowInAt r 16)=1)
    (hrow17 : wordAt r 17++R 17=P17++[12,12,0])
    (hone17 : exitCarry P17 (lowInAt r 17)=1)
    (hrow19 : wordAt r 19++R 19=P19++[11,6])
    (hone19 : exitCarry P19 (lowInAt r 19)=1)
    (hsteps : ∀ t, 16≤t → t<20 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    False := by
  have h16 := hsteps 16 (by decide) (by decide)
  have h17 := hsteps 17 (by decide) (by decide)
  have h18 := hsteps 18 (by decide) (by decide)
  have h19 := hsteps 19 (by decide) (by decide)
  have hPne := prefix_nonempty r (R 16) P16 hrow16
  rcases List.eq_nil_or_concat P16 with hp0|⟨Q16,a,hP⟩
  · exact hPne hp0
  · rw [List.concat_eq_append] at hP
    have hX16 : wordAt r 16++R 16=Q16++[a,9,2,9,10] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hrow16
    have h16' : Accept (rightFrameAtCut r 16) (Q16++[a,9,2,9,10])
        (wordAt r 17++R 17) := by
      rw [←hX16]
      exact h16
    let c16 := exitCarry Q16 (lowInAt r 16)
    have hq16 : (a+c16)/10=1 := by
      have hh := hone16
      rw [hP] at hh
      simpa only [exit_append,exitCarry,c16] using hh
    let G := a%10
    have hG : G≤9 := remainder_bound a
    have hw16 := existingSeventeenResetWindow16 r (Q16++[a,9,2,9,10])
      (wordAt r 17++R 17) h16'
    obtain ⟨Q17,hQ17⟩ := even_window_split Q16 [9,2,9,10] a
      (lowInAt r 16) 1 0 (highAAt r 16)
    have hX17 : wordAt r 17++R 17=Q17++[G,12,12,0] := by
      have hh := hQ17.symm.trans (by simpa only [Nat.zero_add] using hw16)
      change Q17++evenTail [a,9,2,9,10] c16 1 0=(wordAt r 17++R 17)++[2] at hh
      rw [extended_image16 a c16 hq16] at hh
      have he : (Q17++[G,12,12,0])++[2]=(wordAt r 17++R 17)++[2] := by
        simpa only [G,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hsame17 : (Q17++[G])++[12,12,0]=P17++[12,12,0] := by
      simpa only [List.append_assoc,List.singleton_append] using hX17.symm.trans hrow17
    have hprefix17 : Q17++[G]=P17 := List.append_cancel_right hsame17
    have h17' : Accept (rightFrameAtCut r 17) (Q17++[G,12,12,0])
        (wordAt r 18++R 18) := by
      rw [←hX17]
      exact h17
    let c17 := exitCarry Q17 (lowInAt r 17)
    have hc17 : c17≤1 := prefix_bound r 17 Q17 [G,12,12,0]
      (wordAt r 18++R 18) h17'
    have hq17 : (G+c17)/10=1 := by
      have hh := hone17
      rw [←hprefix17] at hh
      simpa only [exit_append,exitCarry,c17] using hh
    have hselected := nine_carry_select G c17 hG hc17 hq17
    have hw17 := existingSeventeenResetWindow17 r (Q17++[G,12,12,0])
      (wordAt r 18++R 18) h17'
    obtain ⟨Q18,hQ18⟩ := odd_window_split Q17 [G,12,12,0] (lowInAt r 17) 2
    have hX18 : wordAt r 18++R 18=Q18++[0,6,5,1] := by
      have hh := hQ18.symm.trans hw17
      change Q18++oddTail [G,12,12,0] c17 2=(wordAt r 18++R 18)++[4] at hh
      rw [hselected.1,hselected.2,fixed_image17] at hh
      have he : (Q18++[0,6,5,1])++[4]=(wordAt r 18++R 18)++[4] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have h18' : Accept (rightFrameAtCut r 18) (Q18++[0,6,5,1])
        (wordAt r 19++R 19) := by
      rw [←hX18]
      exact h18
    let c18 := exitCarry Q18 (lowInAt r 18)
    have hc18 : c18≤1 := prefix_bound r 18 Q18 [0,6,5,1]
      (wordAt r 19++R 19) h18'
    have hw18 := existingSeventeenResetWindow18 r (Q18++[0,6,5,1])
      (wordAt r 19++R 19) h18'
    obtain ⟨Q19,hQ19⟩ := even_window_split Q18 [6,5,1] 0
      (lowInAt r 18) 0 4 (highAAt r 18)
    have hX19 : wordAt r 19++R 19=Q19++[6,11,6] := by
      have hh := hQ19.symm.trans hw18
      change Q19++evenTail [0,6,5,1] c18 0 4=(wordAt r 19++R 19)++[5] at hh
      rw [fixed_image18 c18 hc18] at hh
      have he : (Q19++[6,11,6])++[5]=(wordAt r 19++R 19)++[5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right he).symm
    have hsame19 : (Q19++[6])++[11,6]=P19++[11,6] := by
      simpa only [List.append_assoc,List.singleton_append] using hX19.symm.trans hrow19
    have hprefix19 : Q19++[6]=P19 := List.append_cancel_right hsame19
    have h19' : Accept (rightFrameAtCut r 19) (Q19++[6,11,6])
        (wordAt r 20++R 20) := by
      rw [←hX19]
      exact h19
    have hc19 : exitCarry Q19 (lowInAt r 19)≤1 :=
      prefix_bound r 19 Q19 [6,11,6] (wordAt r 20++R 20) h19'
    have hbad : (6+exitCarry Q19 (lowInAt r 19))/10=1 := by
      have hh := hone19
      rw [←hprefix19] at hh
      simpa only [exit_append,exitCarry] using hh
    exact six_cannot_carry (exitCarry Q19 (lowInAt r 19)) hc19 hbad

#print axioms phase17_twelve_one_prefix_impossible
end NeutralNineCap.EightBulkPhaseSeventeenTwelveResetObstruction
