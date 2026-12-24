import P196.NeutralNineCap.EightBulkOuterTail
import P196.N76MovingCutPorts.PhysicalLeft

/-! The other two odd moving-crop types at the actual eight-band right
interface. The old generic two-window projection and its normalizer bridge
are imported unchanged. The checked38-step physical/word/port covariance
then covers every later occurrence; no six-case classifier is repeated.

The rows are independent complete physical inputs. These necessary tail
conditions do not force a head, a full extra bulk copy, or a front speed.
-/
namespace NeutralNineCap.EightBulkOuterCrops

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth NeutralNineCap.FrontierZeroCycle

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- An actual two-edge outer-tail rule. The discarded coefficient is the
cut's actual vPrevAt; both low exits are normalized from the full rows. -/
def OuterTailRule (r t z e : Nat) : Prop :=
  ∀ R0 R1 R2 : List Nat,
    Accept (rightFrameAtCut r t) (wordAt r t++R0) (wordAt r (t+1)++R1) →
    Accept (rightFrameAtCut r (t+1)) (wordAt r (t+1)++R1) (wordAt r (t+2)++R2) →
    exitCarry (wordAt r t++R0) (lowInAt r t)=0 ∧
    exitCarry (wordAt r (t+1)++R1) (lowInAt r (t+1))=e ∧
    (∃ P, R1=P++[z]) ∧
    aligned (wordAt r t++R0) (lowInAt r t) 0++[z]=
      [vPrevAt r t]++(wordAt r (t+1)++R1)

private def cropFrame (l b v : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,1,[b],[],[b],true,true,[b+1],[],[b],true,true,[v],[]⟩

private def afterFrame (i : Fin 6) (l d : Nat) : PeriodicCapGluing.CapFrame :=
  let f := N76MovingCutPorts.oddCuts i
  ⟨l,f.nextHighIn,0,[f.nextLowHead0],[d],[],true,true,
    [f.nextLowHead1],[d],[],true,true,[],[f.nextTarget]⟩

private theorem even_word_avoids (a r t : Nat)
    (ht : EightBulkRotation.phase t%2=0) (ha : a∉eightEven) : a∉wordAt r t := by
  intro hx
  simp only [wordAt,ht,ite_true] at hx
  change a∈eightEven.drop (((shift t+r)%8)%8)++
    eightEven.take (((shift t+r)%8)%8) at hx
  rcases List.mem_append.mp hx with hd|hh
  · exact ha (List.mem_of_mem_drop hd)
  · exact ha (List.mem_of_mem_take hh)

/- All nontrivial rightmost-cell arithmetic below is the existing
odd_two_window_projection. The new work is supplying the complete actual
synthetic frames and showing their forced coefficient lies in the cap. -/
private theorem from_actual_frames (r t b : Nat) (i : Fin 6)
    (hf0 : rightFrameAtCut r t=cropFrame (lowInAt r t) b (vPrevAt r t))
    (hf1 : rightFrameAtCut r (t+1)=afterFrame i (lowInAt r (t+1)) (highAAt r (t+1)))
    (hb0 : 2*b=(N76MovingCutPorts.oddCuts i).added0)
    (hb1 : 2*b+1=(N76MovingCutPorts.oddCuts i).added1)
    (hz0 : (N76MovingCutPorts.oddCuts i).added0=(N76MovingCutPorts.oddCuts i).forcedTail)
    (hnot : (N76MovingCutPorts.oddCuts i).forcedTail∉wordAt r (t+1)) :
    OuterTailRule r t (N76MovingCutPorts.oddCuts i).forcedTail
      (N76MovingCutPorts.oddCuts i).forcedNextExit := by
  intro R0 R1 R2 h0 h1
  let X := wordAt r t++R0
  let Y := wordAt r (t+1)++R1
  let Z := wordAt r (t+2)++R2
  let l := lowInAt r t
  let l' := lowInAt r (t+1)
  let e := exitCarry X l
  have hX : bounded X := h0.1
  have hYb : bounded Y := h1.1
  have he : e≤1 := exit_bound X l (lowInAt_le r t) hX
  have hw0 : window X l 0 [b+e] [] [b]=[vPrevAt r t]++Y := by
    rw [hf0] at h0
    have hec : e=0 ∨ e=1 := by omega
    rcases hec with hcase|hcase
    all_goals
      dsimp only [e,X,l] at hcase
      simpa only [frameWindow,cropFrame,e,X,Y,l,hcase,
        Nat.one_ne_zero,ite_true,ite_false,ite_self,Nat.add_zero,List.append_nil]
        using h0.2.2.1
  have hw1 : window Y l' (N76MovingCutPorts.oddCuts i).nextHighIn
      [if exitCarry Y l'=0 then (N76MovingCutPorts.oddCuts i).nextLowHead0
       else (N76MovingCutPorts.oddCuts i).nextLowHead1]
      [highAAt r (t+1)] []=Z++[(N76MovingCutPorts.oddCuts i).nextTarget] := by
    rw [hf1] at h1
    by_cases hh : exitCarry Y l'=0
    all_goals
      dsimp only [Y,l'] at hh
      simpa only [frameWindow,afterFrame,Y,Z,l',hh,ite_true,ite_false,ite_self,
        List.nil_append] using h1.2.2.1
  have hYn : Y≠[] := by
    intro hh
    have hlen := congrArg List.length hh
    simp only [Y,List.length_append,wordAt_length,List.length_nil] at hlen
    omega
  rcases List.eq_nil_or_concat Y with hn|⟨A,y,hY⟩
  · exact False.elim (hYn hn)
  · rw [List.concat_eq_append] at hY
    have hA : bounded A := by
      intro a ha
      apply hYb a
      rw [hY]
      exact List.mem_append_left [y] ha
    have hnorm : ∀ Q c, N76MovingCutPorts.norm Q c=(digits Q c,exitCarry Q c) := by
      intro Q c
      exact (N76MovingCutPhysical.norm_eq_actual Q c).trans (N76LiteralBridge.norm_eq Q c)
    have hadd : (b+e)+b=(N76MovingCutPorts.oddCuts i).newTail e := by
      unfold N76MovingCutPorts.OddCut.newTail
      have hec : e=0 ∨ e=1 := by omega
      rcases hec with he0|he1
      · simp only [he0,ite_true]
        omega
      · simp only [he1,Nat.one_ne_zero,ite_false]
        omega
    have hfirst := hw0
    rw [hY] at hfirst
    have hsecond := congrArg List.getLast? hw1
    rw [hY] at hsecond
    simp only [List.getLast?_concat] at hsecond
    have hproj := N76MovingCutPorts.odd_two_window_projection i X A y l 0 l'
      (b+e) b (highAAt r (t+1)) [vPrevAt r t] hX hA
      (lowInAt_le r t) (lowInAt_le r (t+1))
      (by simpa only [hnorm] using hadd)
      (by simpa only [hnorm,window,List.nil_append] using hfirst)
      (by simpa only [hnorm,window,List.append_nil,List.singleton_append] using hsecond)
    have hresult : e=0 ∧ y=(N76MovingCutPorts.oddCuts i).forcedTail ∧
        exitCarry (A++[y]) l'=(N76MovingCutPorts.oddCuts i).forcedNextExit := by
      simpa only [hnorm] using hproj
    have htail : ∃ P, R1=P++[(N76MovingCutPorts.oddCuts i).forcedTail] := by
      rcases List.eq_nil_or_concat R1 with hnil|⟨P,a,hR1⟩
      · have hm : (N76MovingCutPorts.oddCuts i).forcedTail∈Y := by
          rw [hY,hresult.2.1]
          simp
        exact False.elim (hnot (by simpa only [Y,hnil,List.append_nil] using hm))
      · rw [List.concat_eq_append] at hR1
        have hh := congrArg (fun W : List Nat => W.getLastD 0) hY
        have ha : a=(N76MovingCutPorts.oddCuts i).forcedTail := by
          simpa only [Y,hR1,←List.append_assoc,List.getLastD_concat,hresult.2.1] using hh
        exact ⟨P,by simpa only [ha] using hR1⟩
    have hnext : exitCarry Y l'=(N76MovingCutPorts.oddCuts i).forcedNextExit := by
      rw [hY]
      exact hresult.2.2
    have hpq : (b+e)+b=(N76MovingCutPorts.oddCuts i).forcedTail := by
      rw [hadd,N76MovingCutPorts.OddCut.newTail,hresult.1,if_pos rfl,hz0]
    refine ⟨hresult.1,hnext,htail,?_⟩
    rw [odd_window] at hw0
    simpa only [List.zipWith_cons_cons,List.zipWith_nil_left,hpq] using hw0

/-- The second odd crop emits terminal10 and the next full low exit1,
with the actual phase16 physical high inlet1 and target-right coefficient2. -/
theorem crop15_rule (r : Nat) : OuterTailRule r 15 10 1 := by
  exact from_actual_frames r 15 5 (1:Fin 6) rfl rfl (by decide) (by decide) rfl
    (even_word_avoids 10 r 16 (by decide) (by decide))

/-- The third odd crop emits terminal4 and the next full low exit0,
with the actual phase38 physical high inlet1 and target-right coefficient5. -/
theorem crop37_rule (r : Nat) : OuterTailRule r 37 4 0 := by
  exact from_actual_frames r 37 2 (2:Fin 6) rfl rfl (by decide) (by decide) rfl
    (even_word_avoids 4 r 38 (by decide) (by decide))

/-- Existing physical, word, and port covariance transports the entire
two-edge rule. The cap lists themselves are neither cropped nor replaced. -/
theorem rule_time38 (r t z e : Nat) :
    OuterTailRule r (t+38) z e ↔ OuterTailRule (r+5) t z e := by
  have h1 : t+38+1=(t+1)+38 := by omega
  have h2 : t+38+2=(t+2)+38 := by omega
  simp only [OuterTailRule,h1,h2,right_frame_time38,word_time38,
    (ports_time38 r t).1,(ports_time38 r (t+1)).1,(ports_time38 r t).2.2.2]

private theorem rule_many38 (t z e : Nat) (h : ∀ r, OuterTailRule r t z e)
    (n r : Nat) : OuterTailRule r (t+38*n) z e := by
  induction n generalizing r with
  | zero => simpa only [Nat.mul_zero,Nat.add_zero] using h r
  | succ n ih =>
      have ht : t+38*(n+1)=(t+38*n)+38 := by omega
      rw [ht,rule_time38]
      exact ih (r+5)

/-- All38-shifted occurrences of the checked first crop, including45. -/
theorem crop7_all38 (n r : Nat) : OuterTailRule r (7+38*n) 10 1 :=
  rule_many38 7 10 1 (fun s => EightBulkOuterTail.first_crop_outer_tail s) n r

/-- All38-shifted occurrences of the second crop, including53. -/
theorem crop15_all38 (n r : Nat) : OuterTailRule r (15+38*n) 10 1 :=
  rule_many38 15 10 1 crop15_rule n r

/-- All38-shifted occurrences of the third crop, including75 and the
true whole-clock closing phases. Its two complete edges remain explicit. -/
theorem crop37_all38 (n r : Nat) : OuterTailRule r (37+38*n) 4 0 :=
  rule_many38 37 4 0 crop37_rule n r

#print axioms crop15_rule
#print axioms crop37_rule
#print axioms rule_time38
#print axioms crop7_all38
#print axioms crop15_all38
#print axioms crop37_all38

end NeutralNineCap.EightBulkOuterCrops
