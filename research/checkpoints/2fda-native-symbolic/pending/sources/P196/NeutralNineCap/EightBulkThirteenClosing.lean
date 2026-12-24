import Lean.PrivateName
import P196.NeutralNineCap.EightBulkCorridorMiddle

/-! The actual phase12 suffix reaches terminal11 at phase14,
whose forced output terminal6 contradicts the physical border5.
The original public edge hypotheses are preserved. -/
namespace NeutralNineCap.EightBulkThirteenClosing
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

macro "existingThirteenClosingLocalFrame" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorMiddle
    `NeutralNineCap.EightBulkCorridorMiddle.local_frame))
macro "existingThirteenClosingLocalPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkCorridorMiddle
    `NeutralNineCap.EightBulkCorridorMiddle.local_ports))
macro "existingThirteenClosingWindow16" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window16))
macro "existingThirteenClosingWindow17" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window17))
macro "existingThirteenClosingWindow18" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkAfterSecondCrop
    `NeutralNineCap.EightBulkAfterSecondCrop.window18))

private theorem window13 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 13) X Z) :
    window X (lowInAt r 13) 0 [2+exitCarry X (lowInAt r 13)] [] [2]=Z++[4] := by
  have h' : Accept (rightFrameAtCut (r+7) 17) X Z := by
    rw [←existingThirteenClosingLocalFrame r 13 (Or.inr (Or.inl rfl))]
    exact h
  have hl := (existingThirteenClosingLocalPorts r 13 ⟨by decide,by decide⟩).1
  simpa only [←hl] using existingThirteenClosingWindow17 (r+7) X Z h'

private theorem window14 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 14) X Z) :
    window X (lowInAt r 14) 0 [4+exitCarry X (lowInAt r 14)]
      [highAAt r 14] []=Z++[5] := by
  have h' : Accept (rightFrameAtCut (r+7) 18) X Z := by
    rw [←existingThirteenClosingLocalFrame r 14 (Or.inr (Or.inr rfl))]
    exact h
  have hl := (existingThirteenClosingLocalPorts r 14 ⟨by decide,by decide⟩).1
  have hh := (existingThirteenClosingLocalPorts r 14 ⟨by decide,by decide⟩).2
  simpa only [←hl,←hh] using existingThirteenClosingWindow18 (r+7) X Z h'

private def oddFrame (l : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[5],[],[5],true,true,[6],[],[5],true,true,[],[10]⟩
private def evenFrame (l j : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,1,0,[0],[j],[],true,true,[1],[j],[],true,true,[],[5]⟩

private theorem window19 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 19) X Z) :
    window X (lowInAt r 19) 0 [5+exitCarry X (lowInAt r 19)] [] [5]=Z++[10] := by
  have he : (1+(r+1))%8=(2+r)%8 := by omega
  have hl : lowInAt (r+1) 9=lowInAt r 19 := by
    simp only [lowInAt,EightBulkRotation.phase,shift,
      Nat.reduceMod,Nat.reduceMul,Nat.reduceDiv,he]
  have h' : Accept (rightFrameAtCut (r+1) 9) X Z := by
    change Accept (oddFrame (lowInAt (r+1) 9)) X Z
    change Accept (oddFrame (lowInAt r 19)) X Z at h
    rw [hl]
    exact h
  simpa only [hl] using existingCorridorAdvanceWindow9 (r+1) X Z h'

private theorem window20 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 20) X Z) :
    window X (lowInAt r 20) 1 [exitCarry X (lowInAt r 20)]
      [highAAt r 20] []=Z++[5] := by
  have he : (1+(r+1))%8=(2+r)%8 := by omega
  have hl : lowInAt (r+1) 10=lowInAt r 20 := by
    simp only [lowInAt,EightBulkRotation.phase,shift,
      Nat.reduceMod,Nat.reduceMul,Nat.reduceDiv,he]
  have hw : wordAt (r+1) 10=wordAt r 20 := by
    simp only [wordAt,EightBulkRotation.phase,shift,
      Nat.reduceMod,Nat.reduceMul,Nat.reduceDiv,he]
  have hi : highInAt (r+1) 10=highInAt r 20 := by
    simp only [highInAt,EightBulkRotation.phase,shift,
      Nat.reduceMod,Nat.reduceMul,Nat.reduceDiv,he]
  have hh : highAAt (r+1) 10=highAAt r 20 := by
    simp only [highAAt,hw,hi]
  have h' : Accept (rightFrameAtCut (r+1) 10) X Z := by
    change Accept (evenFrame (lowInAt (r+1) 10) (highAAt (r+1) 10)) X Z
    change Accept (evenFrame (lowInAt r 20) (highAAt r 20)) X Z at h
    rw [hl,hh]
    exact h
  simpa only [hl,hh] using existingCorridorMiddleWindow10 (r+1) X Z h'

private theorem even_twelve (c : Nat) (hc : c≤1) :
    evenTail [18,4,10] c 1 0=[13,5,2] := by
  have hd : (18+c)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hd]

private theorem odd_thirteen (c : Nat) (hc : c≤1) :
    oddTail [13,5] c 2=[6+c,11,4] := by
  have hd : (13+c)/10=1 := by omega
  have hm : (13+c)%10=3+c := by omega
  have hs : 3+c+3=6+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hs]

private theorem even_fourteen (c e : Nat) (hc : c≤1) (he : e≤1) :
    evenTail [6+c,11] e 0 4=[8+c,6] := by
  have hd : (6+c+e)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (6+c+1)%10=7+c := by
    rw [Nat.mod_eq_of_lt (show 6+c+1<10 by omega)]
    omega
  have hs : 1+(7+c)=8+c := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hs]

/-- The actual phase12 suffix is already incompatible with the
physical phase14 border. The original complete interface is unchanged. -/
theorem phase_twelve_eighteen_four_impossible
    (r : Nat) (R : Nat → List Nat) (P : List Nat)
    (hsource : wordAt r 12++R 12=P++[18,4,10])
    (hsteps : ∀ t, 12≤t → t≤20 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) : False := by
  let X : Nat → List Nat := fun t => wordAt r t++R t
  have h12 := hsteps 12 (by decide) (by decide)
  have h13 := hsteps 13 (by decide) (by decide)
  have h14 := hsteps 14 (by decide) (by decide)
  change X 12=P++[18,4,10] at hsource
  let c12 := exitCarry P (lowInAt r 12)
  have hc12 : c12≤1 := exit_bound P (lowInAt r 12) (lowInAt_le r 12) (by
    intro a ha
    apply h12.1 a
    change a∈X 12
    rw [hsource]
    exact List.mem_append_left [18,4,10] ha)
  have hw12 := existingCorridorMiddleWindow12 r (X 12) (X 13) h12
  rw [hsource] at hw12
  obtain ⟨P13,hP13⟩ := even_window_split P [4,10] 18
    (lowInAt r 12) 1 0 (highAAt r 12)
  have hs13 : X 13=P13++[13,5] := by
    have he := hP13.symm.trans (by simpa only [Nat.zero_add] using hw12)
    change P13++evenTail [18,4,10] c12 1 0=X 13++[2] at he
    rw [even_twelve c12 hc12] at he
    have hh : (P13++[13,5])++[2]=X 13++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c13 := exitCarry P13 (lowInAt r 13)
  have hc13 : c13≤1 := exit_bound P13 (lowInAt r 13) (lowInAt_le r 13) (by
    intro a ha
    apply h13.1 a
    change a∈X 13
    rw [hs13]
    exact List.mem_append_left [13,5] ha)
  have hw13 := window13 r (X 13) (X 14) h13
  rw [hs13] at hw13
  obtain ⟨P14,hP14⟩ := odd_window_split P13 [13,5] (lowInAt r 13) 2
  have hs14 : X 14=P14++[6+c13,11] := by
    have he := hP14.symm.trans hw13
    change P14++oddTail [13,5] c13 2=X 14++[4] at he
    rw [odd_thirteen c13 hc13] at he
    have hh : (P14++[6+c13,11])++[4]=X 14++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c14 := exitCarry P14 (lowInAt r 14)
  have hc14 : c14≤1 := exit_bound P14 (lowInAt r 14) (lowInAt_le r 14) (by
    intro a ha
    apply h14.1 a
    change a∈X 14
    rw [hs14]
    exact List.mem_append_left [6+c13,11] ha)
  have hw14 := window14 r (X 14) (X 15) h14
  rw [hs14] at hw14
  obtain ⟨P15,hP15⟩ := even_window_split P14 [11] (6+c13)
    (lowInAt r 14) 0 4 (highAAt r 14)
  have he := hP15.symm.trans hw14
  change P15++evenTail [6+c13,11] c14 0 4=X 15++[5] at he
  rw [even_fourteen c13 c14 hc13 hc14] at he
  have hcat : (P15++[8+c13])++[6]=X 15++[5] := by
    simpa only [List.append_assoc,List.singleton_append] using he
  have hl := congrArg (fun L : List Nat => L.getLastD 0) hcat
  have hbad : (6:Nat)=5 := by
    simpa only [List.getLastD_concat] using hl
  exact (by decide : (6:Nat)≠5) hbad

#print axioms phase_twelve_eighteen_four_impossible
end NeutralNineCap.EightBulkThirteenClosing
