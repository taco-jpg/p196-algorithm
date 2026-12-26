import P196.NeutralNineCap.EightBulkTwoNinesTwoElevenCorridor
import P196.NeutralNineCap.EightBulkThirteenClosing

/-! SOURCE ONLY, pending strict verification. The actual phase7 first exit
cannot be high: after the original crop it would force the phase12 suffix
[7,13,10], whose physical phase14 output border is impossible. All rows
belong to the same original positive304*k return. -/
namespace NeutralNineCap.EightBulkTwoNinesPhaseSevenCarry
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingTwoNinesCarryWindow13" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenClosing
    `NeutralNineCap.EightBulkThirteenClosing.window13))
macro "existingTwoNinesCarryWindow14" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkThirteenClosing
    `NeutralNineCap.EightBulkThirteenClosing.window14))

private theorem image12 (c : Nat) (hc : c≤1) :
    evenTail [7,13,10] c 1 0=[11,5,2] := by
  have hq : (7+c)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hq]

private theorem image13 (c : Nat) (hc : c≤1) :
    oddTail [11,5] c 2=[2+c,11,4] := by
  have hq : (11+c)/10=1 := by omega
  have hm : (11+c)%10=1+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm] <;> omega

private theorem image14 (c e : Nat) (hc : c≤1) (he : e≤1) :
    evenTail [2+c,11] e 0 4=[4+c,6] := by
  have hq : (2+c+e)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (2+c+1)%10=3+c := by omega
  simp [evenTail,digits,exitCarry,hq,hm] <;> omega

/-- Three actual physical edges exclude this phase12 suffix, independently
of the unknown prefix. No return assumption or new boundary is introduced. -/
theorem phase12_seven_thirteen_impossible
    (r : Nat) (P X13 X14 X15 : List Nat)
    (h12 : Accept (rightFrameAtCut r 12) (P++[7,13,10]) X13)
    (h13 : Accept (rightFrameAtCut r 13) X13 X14)
    (h14 : Accept (rightFrameAtCut r 14) X14 X15) : False := by
  let c12 := exitCarry P (lowInAt r 12)
  have hc12 : c12≤1 := exit_bound P (lowInAt r 12) (lowInAt_le r 12)
    (fun x hx => h12.1 x (List.mem_append_left [7,13,10] hx))
  have hw12 := existingCorridorMiddleWindow12 r (P++[7,13,10]) X13 h12
  obtain ⟨P13,hP13⟩ := even_window_split P [13,10] 7
    (lowInAt r 12) 1 0 (highAAt r 12)
  have hs13 : X13=P13++[11,5] := by
    have he := hP13.symm.trans (by simpa only [Nat.zero_add] using hw12)
    change P13++evenTail [7,13,10] c12 1 0=X13++[2] at he
    rw [image12 c12 hc12] at he
    have hh : (P13++[11,5])++[2]=X13++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c13 := exitCarry P13 (lowInAt r 13)
  have hc13 : c13≤1 := exit_bound P13 (lowInAt r 13) (lowInAt_le r 13) (by
    intro x hx
    apply h13.1 x
    rw [hs13]
    exact List.mem_append_left [11,5] hx)
  have hw13 := existingTwoNinesCarryWindow13 r X13 X14 h13
  rw [hs13] at hw13
  obtain ⟨P14,hP14⟩ := odd_window_split P13 [11,5] (lowInAt r 13) 2
  have hs14 : X14=P14++[2+c13,11] := by
    have he := hP14.symm.trans hw13
    change P14++oddTail [11,5] c13 2=X14++[4] at he
    rw [image13 c13 hc13] at he
    have hh : (P14++[2+c13,11])++[4]=X14++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c14 := exitCarry P14 (lowInAt r 14)
  have hc14 : c14≤1 := exit_bound P14 (lowInAt r 14) (lowInAt_le r 14) (by
    intro x hx
    apply h14.1 x
    rw [hs14]
    exact List.mem_append_left [2+c13,11] hx)
  have hw14 := existingTwoNinesCarryWindow14 r X14 X15 h14
  rw [hs14] at hw14
  obtain ⟨P15,hP15⟩ := even_window_split P14 [11] (2+c13)
    (lowInAt r 14) 0 4 (highAAt r 14)
  have he := hP15.symm.trans hw14
  change P15++evenTail [2+c13,11] c14 0 4=X15++[5] at he
  rw [image14 c13 c14 hc13 hc14] at he
  have hcat : (P15++[4+c13])++[6]=X15++[5] := by
    simpa only [List.append_assoc,List.singleton_append] using he
  have hl := congrArg (fun L : List Nat => L.getLastD 0) hcat
  have hbad : (6:Nat)=5 := by
    simpa only [List.getLastD_concat] using hl
  exact (by decide : (6:Nat)≠5) hbad

private theorem high_first_aligned (P : List Nat) (l f : Nat)
    (hf : 1≤f ∧ f≤10) (hc : exitCarry P l≤1)
    (hq : (f+exitCarry P l)/10=1) :
    NeutralRunInverse.aligned (P++[f,10,3,7,7]) l 0=
      NeutralRunInverse.aligned P l 1++
        [(f+exitCarry P l)%10+(f+1)%10,1,7,14,14] := by
  have hr : (f+1)/10=1 := by omega
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry,hq,hr]

private theorem image8 (g c : Nat) (hg : g≤2) (hc : c≤1) :
    evenTail [g,1,7,14,14,10] c 0 4=[g+1,8,12,10,6,5] := by
  have hq : (g+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : g%10=g := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hq,hm] <;> omega

private theorem image9 (g c : Nat) (hg : g≤2) (hc : c≤1) :
    oddTail [g+1,8,12,10,6] c 5=[2*g+2+c,17,5,1,13,10] := by
  have hq : (g+1+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (g+1+c)%10=g+1+c := Nat.mod_eq_of_lt (by omega)
  have hr : (g+1)%10=g+1 := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hr] <;> omega

private theorem image10 (z c : Nat) (hz : 2≤z ∧ z≤7) (hc : c≤1) :
    evenTail [z,17,5,1,13] c 1 0=[z+8,13,6,5,5] := by
  have hq : (z+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hq,hm] <;> omega

private theorem image11 (u c : Nat) (hu : 10≤u ∧ u≤15) (hc : c≤1) :
    oddTail [u,13,6,5] c 5=
      [(u+c)%10+(u+1)%10,7,13,10,10] := by
  have hq : (u+c)/10=1 := by omega
  have hr : (u+1)/10=1 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hr]

/-- The true first crop and all subsequent physical borders belong to the
same original return; its root and period are unchanged. -/
theorem returning_phase7_first_exit_zero
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (f : Nat) (hf : 1≤f ∧ f≤10)
    (h7 : word 7++R 7=P++[f,10,3,7,7]) :
    exitCarry (P++[f]) 0=0 := by
  have hsteps : ∀ t, t<15 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
        (wordAt 0 (t+1)++R (t+1)) := by
    intro t ht
    simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
      Nat.zero_mod,Nat.add_zero] using
      (existingCorridorMiddleEdge k R hk h t (by omega))
  let X : Nat → List Nat := fun t => wordAt 0 t++R t
  have hs7 : wordAt 0 7++R 7=P++[f,10,3,7,7] := h7
  let c7 := exitCarry P (lowInAt 0 7)
  have hc7 : c7≤1 := exit_bound P (lowInAt 0 7) (lowInAt_le 0 7) (by
    intro a ha
    apply (hsteps 7 (by decide)).1 a
    rw [hs7]
    exact List.mem_append_left [f,10,3,7,7] ha)
  have hfirst : exitCarry (P++[f]) 0=(f+c7)/10 := by
    rw [exit_append]
    rfl
  rw [hfirst]
  have hbound : (f+c7)/10≤1 := by omega
  apply Classical.byContradiction
  intro hn
  have hq : (f+c7)/10=1 := by omega
  let g := (f+c7)%10+(f+1)%10
  have hg : g≤2 := by dsimp only [g]; omega
  have ho := EightBulkOuterTail.first_crop_outer_tail 0
    (R 7) (R 8) (R 9) (hsteps 7 (by decide)) (hsteps 8 (by decide))
  have hcrop := ho.2.2.2
  rw [hs7,high_first_aligned P (lowInAt 0 7) f hf hc7 hq] at hcrop
  cases hw : NeutralRunInverse.aligned P (lowInAt 0 7) 1 with
  | nil =>
      rw [hw] at hcrop
      have hl := congrArg List.length hcrop
      simp only [List.length_append,List.length_cons,List.length_nil,wordAt_length] at hl
      omega
  | cons v P8 =>
      rw [hw] at hcrop
      have hs8 : X 8=P8++[g,1,7,14,14,10] := by
        have hh := congrArg List.tail hcrop
        simpa only [g,c7,List.cons_append,List.tail_cons,List.append_assoc,
          List.nil_append] using hh.symm
      let c8 := exitCarry P8 (lowInAt 0 8)
      have hc8 : c8≤1 := exit_bound P8 (lowInAt 0 8) (lowInAt_le 0 8) (by
        intro a ha
        apply (hsteps 8 (by decide)).1 a
        change a∈X 8
        rw [hs8]
        exact List.mem_append_left [g,1,7,14,14,10] ha)
      have hw8 := existingCorridorAdvanceWindow8 0 (X 8) (X 9) (hsteps 8 (by decide))
      rw [hs8] at hw8
      obtain ⟨P9,hP9⟩ := even_window_split P8 [1,7,14,14,10] g
        (lowInAt 0 8) 0 4 (highAAt 0 8)
      have hs9 : X 9=P9++[g+1,8,12,10,6] := by
        have he := hP9.symm.trans hw8
        change P9++evenTail [g,1,7,14,14,10] c8 0 4=X 9++[5] at he
        rw [image8 g c8 hg hc8] at he
        have hh : (P9++[g+1,8,12,10,6])++[5]=X 9++[5] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
        exact (List.append_cancel_right hh).symm
      let c9 := exitCarry P9 (lowInAt 0 9)
      have hc9 : c9≤1 := exit_bound P9 (lowInAt 0 9) (lowInAt_le 0 9) (by
        intro a ha
        apply (hsteps 9 (by decide)).1 a
        change a∈X 9
        rw [hs9]
        exact List.mem_append_left [g+1,8,12,10,6] ha)
      let z := 2*g+2+c9
      have hz : 2≤z ∧ z≤7 := by dsimp only [z]; omega
      have hw9 := existingCorridorAdvanceWindow9 0 (X 9) (X 10) (hsteps 9 (by decide))
      rw [hs9] at hw9
      obtain ⟨P10,hP10⟩ := odd_window_split P9 [g+1,8,12,10,6] (lowInAt 0 9) 5
      have hs10 : X 10=P10++[z,17,5,1,13] := by
        have he := hP10.symm.trans hw9
        change P10++oddTail [g+1,8,12,10,6] c9 5=X 10++[10] at he
        rw [image9 g c9 hg hc9] at he
        have hh : (P10++[z,17,5,1,13])++[10]=X 10++[10] := by
          simpa only [z,List.append_assoc,List.cons_append,List.nil_append] using he
        exact (List.append_cancel_right hh).symm
      let c10 := exitCarry P10 (lowInAt 0 10)
      have hc10 : c10≤1 := exit_bound P10 (lowInAt 0 10) (lowInAt_le 0 10) (by
        intro a ha
        apply (hsteps 10 (by decide)).1 a
        change a∈X 10
        rw [hs10]
        exact List.mem_append_left [z,17,5,1,13] ha)
      let u := z+8
      have hu : 10≤u ∧ u≤15 := by dsimp only [u]; omega
      have hw10 := existingCorridorMiddleWindow10 0 (X 10) (X 11) (hsteps 10 (by decide))
      rw [hs10] at hw10
      obtain ⟨P11,hP11⟩ := even_window_split P10 [17,5,1,13] z
        (lowInAt 0 10) 1 0 (highAAt 0 10)
      have hs11 : X 11=P11++[u,13,6,5] := by
        have he := hP11.symm.trans (by simpa only [Nat.zero_add] using hw10)
        change P11++evenTail [z,17,5,1,13] c10 1 0=X 11++[5] at he
        rw [image10 z c10 hz hc10] at he
        have hh : (P11++[u,13,6,5])++[5]=X 11++[5] := by
          simpa only [u,List.append_assoc,List.cons_append,List.nil_append] using he
        exact (List.append_cancel_right hh).symm
      let c11 := exitCarry P11 (lowInAt 0 11)
      have hc11 : c11≤1 := exit_bound P11 (lowInAt 0 11) (lowInAt_le 0 11) (by
        intro a ha
        apply (hsteps 11 (by decide)).1 a
        change a∈X 11
        rw [hs11]
        exact List.mem_append_left [u,13,6,5] ha)
      have hw11 := existingCorridorMiddleWindow11 0 (X 11) (X 12) (hsteps 11 (by decide))
      rw [hs11] at hw11
      obtain ⟨P12,hP12⟩ := odd_window_split P11 [u,13,6,5] (lowInAt 0 11) 5
      let a := (u+c11)%10+(u+1)%10
      have hs12 : X 12=(P12++[a])++[7,13,10] := by
        have he := hP12.symm.trans hw11
        change P12++oddTail [u,13,6,5] c11 5=X 12++[10] at he
        rw [image11 u c11 hu hc11] at he
        have hh : ((P12++[a])++[7,13,10])++[10]=X 12++[10] := by
          simpa only [a,List.append_assoc,List.cons_append,List.nil_append] using he
        exact (List.append_cancel_right hh).symm
      have h12 := hsteps 12 (by decide)
      change Accept (rightFrameAtCut 0 12) (X 12) (X 13) at h12
      rw [hs12] at h12
      exact phase12_seven_thirteen_impossible 0 (P12++[a]) (X 13) (X 14) (X 15)
        h12 (hsteps 13 (by decide)) (hsteps 14 (by decide))

/-- Strengthen the predecessor2/11 corridor with its actual first prefix
exit0, while retaining the already forced next exit1. -/
theorem returning_full_two_eleven_phase7_carry
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (b : Nat) (hb : b=2 ∨ b=11)
    (hroot : word 0++R 0=P++[b,0,7,9,9,5,5,1,4]) :
    ∃ P7 f, word 7++R 7=P7++[f,10,3,7,7] ∧
      1≤f ∧ f≤9 ∧ f≠6 ∧ exitCarry (P7++[f]) 0=0 ∧
      exitCarry (P7++[f,10]) 0=1 := by
  obtain ⟨P7,f,h7,hf0,hf1,hf6,hcarry⟩ :=
    EightBulkTwoNinesTwoElevenCorridor.returning_full_two_eleven_phase7
      k R hk h P b hb hroot
  have hz := returning_phase7_first_exit_zero k R hk h P7 f ⟨hf0,hf1⟩ h7
  have hf9 : f≤9 := by
    have he : (f+exitCarry P7 0)/10=0 := by
      rw [exit_append] at hz
      exact hz
    omega
  exact ⟨P7,f,h7,hf0,hf9,hf6,hz,hcarry⟩

theorem returning_cap_two_eleven_phase7_carry
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (b : Nat) (hb : b=2 ∨ b=11)
    (hroot : R 0=P++[b,0,7,9,9,5,5,1,4]) :
    ∃ P7 f, word 7++R 7=P7++[f,10,3,7,7] ∧
      1≤f ∧ f≤9 ∧ f≠6 ∧ exitCarry (P7++[f]) 0=0 ∧
      exitCarry (P7++[f,10]) 0=1 := by
  apply returning_full_two_eleven_phase7_carry k R hk h (word 0++P) b hb
  rw [hroot,List.append_assoc]

#print axioms phase12_seven_thirteen_impossible
#print axioms returning_phase7_first_exit_zero
#print axioms returning_full_two_eleven_phase7_carry
#print axioms returning_cap_two_eleven_phase7_carry
end NeutralNineCap.EightBulkTwoNinesPhaseSevenCarry
