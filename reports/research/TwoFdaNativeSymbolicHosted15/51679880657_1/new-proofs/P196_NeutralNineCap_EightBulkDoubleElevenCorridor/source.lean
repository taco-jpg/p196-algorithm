import Lean.PrivateName
import P196.NeutralNineCap.EightBulkTenPhaseTwo

/-! One further actual predecessor constraint in the first-crop corridor.
The phase5 carry comes from the same source prefix; the phase7 upper
bound comes from the same target prefix. No new table or row census. -/
namespace NeutralNineCap.EightBulkDoubleElevenCorridor
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction
open NeutralNineCap.EightBulkCuts NeutralNineCap.EightBulkWidth
open NeutralNineCap.EightBulkCorridorRefinement
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingDoubleElevenSmallSeven" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTenPhaseTwo
    `NeutralNineCap.EightBulkTenPhaseTwo.phase_seven_small_predecessor_impossible))

private theorem odd_five (b c : Nat) (hq : (b+c)/10=1) :
    oddTail [b,11,11,6] c 5=
      [(b+c)%10+(b+1)%10,4,3,13,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem even_six (u e : Nat) (hu : u≤18) (he : e≤1) :
    evenTail [u,4,3,13] e 1 0=
      [4+(u+e)/10+u%10,7,7,5] := by
  have hq : (u+e)/10≤1 := by omega
  have hm : (4+(u+e)/10)%10=4+(u+e)/10 := Nat.mod_eq_of_lt (by omega)
  have hd : (4+(u+e)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem middle_options (u e : Nat) (hu : u≤18) (he : e≤1)
    (hlo : 7≤4+(u+e)/10+u%10) (hhi : 4+(u+e)/10+u%10≤9) :
    u=3 ∨ u=4 ∨ u=5 ∨ u=12 ∨ u=13 ∨ u=14 := by
  by_cases hu9 : u=9
  · have hm : u%10=9 := by omega
    omega
  · by_cases hul : u<9
    · have hm : u%10=u := Nat.mod_eq_of_lt (by omega)
      have hd : (u+e)/10=0 := Nat.div_eq_of_lt (by omega)
      omega
    · have hm : u%10=u-10 := by omega
      have hd : (u+e)/10=1 := by omega
      omega

private theorem predecessor_options (b c : Nat) (hb : b≤18) (hc : c≤1)
    (hq : (b+c)/10=1)
    (hu : (b+c)%10+(b+1)%10=3 ∨
      (b+c)%10+(b+1)%10=4 ∨ (b+c)%10+(b+1)%10=5 ∨
      (b+c)%10+(b+1)%10=12 ∨ (b+c)%10+(b+1)%10=13 ∨
      (b+c)%10+(b+1)%10=14) :
    (b=11 ∧ c=0) ∨ (b=11 ∧ c=1) ∨ (b=12 ∧ c=0) ∨
    (b=15 ∧ c=1) ∨ (b=16 ∧ c=0) ∨ (b=16 ∧ c=1) := by
  by_cases hb9 : b=9
  · have hc1 : c=1 := by omega
    rw [hb9,hc1] at hu
    omega
  · have hb10 : 10≤b := by omega
    have hm : (b+c)%10=b+c-10 := by omega
    have hm' : (b+1)%10=b-9 := by omega
    rcases hu with h3|h4|h5|h12|h13|h14 <;> omega

/-- Ten actual edges constrain the coefficient and actual incoming carry
before the phase5 suffix[11,11,6], at every spatial cut and arbitrary width. -/
theorem phase_five_double_eleven_options (r : Nat) (R : Nat → List Nat)
    (P : List Nat) (b : Nat)
    (hroot : wordAt r 5++R 5=P++[b,11,11,6])
    (hsteps : ∀ t, 5≤t → t≤14 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1))) :
    (b=11 ∧ exitCarry P (lowInAt r 5)=0) ∨
    (b=11 ∧ exitCarry P (lowInAt r 5)=1) ∨
    (b=12 ∧ exitCarry P (lowInAt r 5)=0) ∨
    (b=15 ∧ exitCarry P (lowInAt r 5)=1) ∨
    (b=16 ∧ exitCarry P (lowInAt r 5)=0) ∨
    (b=16 ∧ exitCarry P (lowInAt r 5)=1) := by
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  have h7 := hsteps 7 (by decide) (by decide)
  have hb : b≤18 := h5.1 b (by rw [hroot]; simp)
  let c := exitCarry P (lowInAt r 5)
  have hc : c≤1 := exit_bound P (lowInAt r 5) (lowInAt_le r 5) (by
    intro a ha
    apply h5.1 a
    rw [hroot]
    exact List.mem_append_left [b,11,11,6] ha)
  have hs5 : wordAt r 5++R 5=(P++[b,11])++[11,6] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨Q5,d,_,_,Q7,_,_,hQ5,hopts,_,hQ7,hcQ7,_,_,_⟩ :=
    first_crop_corridor_refined r (R 5) (R 6) (R 7) (R 8) (R 9)
      (R 10) (R 11) (R 12) (R 13) (P++[b,11]) hs5 h5 h6 h7
      (hsteps 8 (by decide) (by decide)) (hsteps 9 (by decide) (by decide))
      (hsteps 10 (by decide) (by decide)) (hsteps 11 (by decide) (by decide))
      (hsteps 12 (by decide) (by decide))
  have hp5 : (P++[b])++[11]=Q5++[d] := by
    have he : ((P++[b])++[11])++[11,6]=(Q5++[d])++[11,6] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append]
        using hroot.symm.trans hQ5
    exact List.append_cancel_right he
  have hd : 11=d := by
    have hh := congrArg (fun L : List Nat => L.getLastD 0) hp5
    simpa only [List.getLastD_concat] using hh
  have hcQ5 : exitCarry Q5 (lowInAt r 5)=1 := by
    rcases hopts with h11|h16
    · exact h11.2.1
    · omega
  have hprefix5 : P++[b]=Q5 := List.append_cancel_right (by
    simpa only [←hd] using hp5)
  have hq : (b+c)/10=1 := by
    rw [←hprefix5,exit_append] at hcQ5
    simpa only [exitCarry,c] using hcQ5
  let u := (b+c)%10+(b+1)%10
  have hw5 := existingCorridorRefinementWindow5 r
    (wordAt r 5++R 5) (wordAt r 6++R 6) h5
  rw [hroot] at hw5
  obtain ⟨P6,hP6⟩ := odd_window_split P [b,11,11,6] (lowInAt r 5) 5
  have hs6 : wordAt r 6++R 6=P6++[u,4,3,13] := by
    have he := hP6.symm.trans hw5
    change P6++oddTail [b,11,11,6] c 5=(wordAt r 6++R 6)++[10] at he
    rw [odd_five b c hq] at he
    have hh : (P6++[u,4,3,13])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [u,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hu : u≤18 := h6.1 u (by rw [hs6]; simp)
  let e := exitCarry P6 (lowInAt r 6)
  have he : e≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6) (by
    intro a ha
    apply h6.1 a
    rw [hs6]
    exact List.mem_append_left [u,4,3,13] ha)
  let y := 4+(u+e)/10+u%10
  have hy4 : 4≤y := by dsimp only [y]; omega
  have hw6 := existingCorridorRefinementWindow6 r
    (wordAt r 6++R 6) (wordAt r 7++R 7) h6
  rw [hs6] at hw6
  obtain ⟨P7,hP7⟩ := even_window_split P6 [4,3,13] u
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hs7 : wordAt r 7++R 7=P7++[y,7,7] := by
    have ht := hP7.symm.trans (by simpa only [Nat.zero_add] using hw6)
    change P7++evenTail [u,4,3,13] e 1 0=(wordAt r 7++R 7)++[5] at ht
    rw [even_six u e hu he] at ht
    have hh : (P7++[y,7,7])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [y,List.append_assoc,List.cons_append,List.nil_append] using ht
    exact (List.append_cancel_right hh).symm
  have hp7 : Q7=P7++[y] := by
    have ht : Q7++[7,7]=(P7++[y])++[7,7] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ7.symm.trans hs7
    exact List.append_cancel_right ht
  have hcarry7 : (y+exitCarry P7 (lowInAt r 7))/10=0 := by
    rw [hp7,exit_append] at hcQ7
    simpa only [exitCarry] using hcQ7
  have hy9 : y≤9 := by omega
  have hy7 : 7≤y := by
    by_cases hyl : y≤6
    · exact False.elim (existingDoubleElevenSmallSeven r R P7 y hy4 hyl hs7
        (fun t ht0 ht1 => hsteps t (by omega) ht1))
    · omega
  exact predecessor_options b c hb hc hq (middle_options u e hu he hy7 hy9)

#print axioms phase_five_double_eleven_options
end NeutralNineCap.EightBulkDoubleElevenCorridor
