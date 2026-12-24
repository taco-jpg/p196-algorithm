import P196.NeutralNineCap.EightBulkTwelvePredecessors
import P196.NeutralNineCap.EightBulkSixTwelveTail

/-! A local physical obstruction shared by several root branches.
Only the actual phase3 suffix, its own incoming carry, and the complete
physical continuation through edge20 are assumed. -/
namespace NeutralNineCap.EightBulkEightSevenTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

private def oddFrame (l : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[2],[],[2],true,true,[3],[],[2],true,true,[],[4]⟩
private def evenFrame (l j : Nat) : PeriodicCapGluing.CapFrame :=
  ⟨l,0,0,[4],[j],[],true,true,[5],[j],[],true,true,[],[5]⟩

private theorem window3 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 3) X Z) :
    window X (lowInAt r 3) 0 [2+exitCarry X (lowInAt r 3)] [] [2]=Z++[4] := by
  have he : (2+(r+6))%8=r%8 := by omega
  have hl : lowInAt (r+6) 17=lowInAt r 3 := by
    simp only [lowInAt,EightBulkRotation.phase,shift,
      Nat.reduceMod,Nat.reduceMul,Nat.reduceDiv,Nat.zero_add,he]
  have h' : Accept (rightFrameAtCut (r+6) 17) X Z := by
    change Accept (oddFrame (lowInAt (r+6) 17)) X Z
    change Accept (oddFrame (lowInAt r 3)) X Z at h
    rw [hl]
    exact h
  simpa only [hl] using existingThirteenClosingWindow17 (r+6) X Z h'

private theorem window4 (r : Nat) (X Z : List Nat)
    (h : Accept (rightFrameAtCut r 4) X Z) :
    window X (lowInAt r 4) 0 [4+exitCarry X (lowInAt r 4)]
      [highAAt r 4] []=Z++[5] := by
  have he : (2+(r+6))%8=r%8 := by omega
  have hl : lowInAt (r+6) 18=lowInAt r 4 := by
    simp only [lowInAt,EightBulkRotation.phase,shift,
      Nat.reduceMod,Nat.reduceMul,Nat.reduceDiv,Nat.zero_add,he]
  have hw : wordAt (r+6) 18=wordAt r 4 := by
    simp only [wordAt,EightBulkRotation.phase,shift,
      Nat.reduceMod,Nat.reduceMul,Nat.reduceDiv,Nat.zero_add,he]
  have hi : highInAt (r+6) 18=highInAt r 4 := by
    simp only [highInAt,EightBulkRotation.phase,shift,
      Nat.reduceMod,Nat.reduceMul,Nat.reduceDiv,Nat.zero_add,he]
  have hh : highAAt (r+6) 18=highAAt r 4 := by
    simp only [highAAt,hw,hi]
  have h' : Accept (rightFrameAtCut (r+6) 18) X Z := by
    change Accept (evenFrame (lowInAt (r+6) 18) (highAAt (r+6) 18)) X Z
    change Accept (evenFrame (lowInAt r 4) (highAAt r 4)) X Z at h
    rw [hl,hh]
    exact h
  simpa only [hl,hh] using existingThirteenClosingWindow18 (r+6) X Z h'

private theorem odd_three (L c : Nat) (hsmall : L+c<10) :
    oddTail [L,8,7,3,7,5] c 2=[2*L+c,16,14,6,14,10,4] := by
  have hm : (L+c)%10=L+c := Nat.mod_eq_of_lt hsmall
  have hd : (L+c)/10=0 := Nat.div_eq_of_lt hsmall
  have hm' : L%10=L := Nat.mod_eq_of_lt (by omega)
  have hs : L+c+L=2*L+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hm,hd,hm',hs]

private theorem even_four (N c : Nat) (hN : N≤18) (hc : c≤1) :
    evenTail [N,16,14,6,14,10] c 0 4=
      [6+(N+c)/10+(N+1)%10,12,11,11,6,5] := by
  have hq : (N+c)/10≤1 := by omega
  have hm : (16+(N+c)/10)%10=6+(N+c)/10 := by omega
  have hd : (16+(N+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem zero_quotient_lt (a : Nat) (h : a/10=0) : a<10 := by omega

private theorem D_lower (N c : Nat) : 6≤6+(N+c)/10+(N+1)%10 := by omega

private theorem only_six (D c : Nat) (hD : 6≤D)
    (h : D=0 ∨ D=1 ∨ (D=4 ∧ c=1) ∨ D=5 ∨ (D=6 ∧ c=0)) :
    D=6 ∧ c=0 := by
  rcases h with h0|h1|h4|h5|h6 <;> omega


/-- An actual phase3 suffix[8,7,3,7,5] with incoming0 cannot
continue through physical edge20. The complete bulk collar supplies
the extra predecessor used in the two opening projections. -/
theorem phase_three_eight_seven_impossible (r : Nat) (R : Nat → List Nat)
    (P : List Nat)
    (hsource : wordAt r 3++R 3=P++[8,7,3,7,5])
    (hcarry : exitCarry P (lowInAt r 3)=0)
    (hsteps : ∀ t, 3≤t → t≤20 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) : False := by
  have h3 := hsteps 3 (by decide) (by decide)
  have h4 := hsteps 4 (by decide) (by decide)
  have hPne : P≠[] := by
    intro hz
    have hl := congrArg List.length hsource
    simp only [hz,List.length_append,List.length_cons,List.length_nil,
      wordAt_length] at hl
    omega
  rcases List.eq_nil_or_concat P with hz|⟨Q,L,hQ⟩
  · exact False.elim (hPne hz)
  · rw [List.concat_eq_append] at hQ
    have hs3 : wordAt r 3++R 3=Q++[L,8,7,3,7,5] := by
      simpa only [hQ,List.append_assoc,List.singleton_append] using hsource
    let c3 := exitCarry Q (lowInAt r 3)
    have hq3 : (L+c3)/10=0 := by
      rw [hQ,exit_append] at hcarry
      simpa only [exitCarry,c3] using hcarry
    let N := 2*L+c3
    have hw3 := window3 r (wordAt r 3++R 3) (wordAt r 4++R 4) h3
    rw [hs3] at hw3
    obtain ⟨P4,hP4⟩ := odd_window_split Q [L,8,7,3,7,5] (lowInAt r 3) 2
    have hs4 : wordAt r 4++R 4=P4++[N,16,14,6,14,10] := by
      have he := hP4.symm.trans hw3
      change P4++oddTail [L,8,7,3,7,5] c3 2=(wordAt r 4++R 4)++[4] at he
      rw [odd_three L c3 (zero_quotient_lt (L+c3) hq3)] at he
      have hh : (P4++[N,16,14,6,14,10])++[4]=(wordAt r 4++R 4)++[4] := by
        simpa only [N,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hN : N≤18 := h4.1 N (by rw [hs4]; simp)
    let c4 := exitCarry P4 (lowInAt r 4)
    have hc4 : c4≤1 := exit_bound P4 (lowInAt r 4) (lowInAt_le r 4) (by
      intro z hz
      apply h4.1 z
      rw [hs4]
      exact List.mem_append_left [N,16,14,6,14,10] hz)
    let D := 6+(N+c4)/10+(N+1)%10
    have hDmin : 6≤D := D_lower N c4
    have hw4 := window4 r (wordAt r 4++R 4) (wordAt r 5++R 5) h4
    rw [hs4] at hw4
    obtain ⟨P5,hP5⟩ := even_window_split P4 [16,14,6,14,10] N (lowInAt r 4) 0 4
      (highAAt r 4)
    have hs5 : wordAt r 5++R 5=P5++[D,12,11,11,6] := by
      have he := hP5.symm.trans hw4
      change P5++evenTail [N,16,14,6,14,10] c4 0 4=(wordAt r 5++R 5)++[5] at he
      rw [even_four N c4 hN hc4] at he
      have hh : (P5++[D,12,11,11,6])++[5]=(wordAt r 5++R 5)++[5] := by
        simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hout := EightBulkTwelvePredecessors.phase_five_twelve_predecessor_options
      r R P5 D hs5 (fun t ht0 ht1 => hsteps t
        (Nat.le_trans (by decide : 3≤5) ht0)
        (Nat.le_trans ht1 (by decide : 14≤20)))
    obtain ⟨hD,hc5⟩ := only_six D (exitCarry P5 (lowInAt r 5)) hDmin hout.2
    have hs5' : wordAt r 5++R 5=P5++[6,12,11,11,6] := by
      simpa only [hD] using hs5
    exact EightBulkSixTwelveTail.phase_five_six_twelve_impossible
      r R P5 hs5' hc5 (fun t ht0 ht1 => hsteps t
        (Nat.le_trans (by decide : 3≤5) ht0) ht1)

/-- The local obstruction applied to the original complete return.
The phase3 prefix is unrestricted and its carry belongs to that row. -/
theorem returning_phase_three_eight_seven_impossible (k : Nat)
    (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (P : List Nat)
    (hsource : word 3++R 3=P++[8,7,3,7,5])
    (hcarry : exitCarry P 0=0) : False := by
  apply phase_three_eight_seven_impossible 0 R P hsource hcarry
  intro t _htlo ht
  have he := h t (by omega)
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt (by omega)
  simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,Nat.zero_mod,
    Nat.add_zero,hm,existingEightTailWordNext] using he

#print axioms phase_three_eight_seven_impossible
#print axioms returning_phase_three_eight_seven_impossible
end NeutralNineCap.EightBulkEightSevenTail
