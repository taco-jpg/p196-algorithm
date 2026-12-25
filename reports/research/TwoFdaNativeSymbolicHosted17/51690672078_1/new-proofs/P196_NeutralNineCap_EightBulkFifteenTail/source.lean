import P196.NeutralNineCap.EightBulkFifteenPredecessors

/-! The complete root15 corridor is incompatible with its later middle
window. Every carry is tied to an actual displayed prefix, including the
additional predecessor supplied by the retained eight-cell bulk collar. -/
namespace NeutralNineCap.EightBulkFifteenTail

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

private theorem odd_five :
    oddTail [9,15,11,11,6] 1 5=[0,12,4,3,13,10] := by decide

private theorem even_six (c : Nat) (hc : c≤1) :
    evenTail [0,12,4,3,13] c 1 0=[3,7,7,7,5] := by
  have hd : c/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd]

private theorem aligned_seven (c : Nat) (hc : c≤1) :
    NeutralRunInverse.aligned [3,7,7,7] c 0=[6+c,14,14,14] := by
  have hm : (3+c)%10=3+c := Nat.mod_eq_of_lt (by omega)
  have hd : (3+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hs : 3+c+3=6+c := by omega
  simp [NeutralRunInverse.aligned,digits,exitCarry,hm,hd,hs]

private theorem even_eight (c e : Nat) (hc : c≤1) (he : e≤1) :
    evenTail [6+c,14,14,14,10] e 0 4=[11+c,10,10,6,5] := by
  have hd : (6+c+e)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (6+c+1)%10=7+c := by
    have hlt : 6+c+1<10 := by omega
    rw [Nat.mod_eq_of_lt hlt]
    omega
  have hs : 4+(7+c)=11+c := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hs]

private theorem odd_nine (c e : Nat) (hc : c≤1) (he : e≤1) :
    oddTail [11+c,10,10,6] e 5=
      [(11+c+e)%10+(11+c+1)%10,2,1,13,10] := by
  have hd : (11+c+e)/10=1 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd]

/-- The actual phase5 suffix[9,15,11,11,6] with incoming1 forces the
forbidden phase10 predecessor2. The real first crop is retained. -/
theorem phase_five_nine_fifteen_impossible (r : Nat) (R : Nat → List Nat)
    (P : List Nat)
    (hsource : wordAt r 5++R 5=P++[9,15,11,11,6])
    (hcarry : exitCarry P (lowInAt r 5)=1)
    (hsteps : ∀ t, 5≤t → t≤14 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) : False := by
  let X : Nat → List Nat := fun t => wordAt r t++R t
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  have h7 := hsteps 7 (by decide) (by decide)
  have h8 := hsteps 8 (by decide) (by decide)
  have h9 := hsteps 9 (by decide) (by decide)
  change X 5=P++[9,15,11,11,6] at hsource
  have hw5 := existingCorridorRefinementWindow5 r (X 5) (X 6) h5
  rw [hsource] at hw5
  obtain ⟨P6,hP6⟩ := odd_window_split P [9,15,11,11,6] (lowInAt r 5) 5
  have hs6 : X 6=P6++[0,12,4,3,13] := by
    have he := hP6.symm.trans hw5
    change P6++oddTail [9,15,11,11,6] (exitCarry P (lowInAt r 5)) 5=
      X 6++[10] at he
    rw [hcarry,odd_five] at he
    have hh : (P6++[0,12,4,3,13])++[10]=X 6++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c6 := exitCarry P6 (lowInAt r 6)
  have hc6 : c6≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6) (by
    intro a ha
    apply h6.1 a
    change a ∈ X 6
    rw [hs6]
    exact List.mem_append_left [0,12,4,3,13] ha)
  have hw6 := existingCorridorRefinementWindow6 r (X 6) (X 7) h6
  rw [hs6] at hw6
  obtain ⟨P7,hP7⟩ := even_window_split P6 [12,4,3,13] 0
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hs7 : X 7=P7++[3,7,7,7] := by
    have he := hP7.symm.trans (by simpa only [Nat.zero_add] using hw6)
    change P7++evenTail [0,12,4,3,13] c6 1 0=X 7++[5] at he
    rw [even_six c6 hc6] at he
    have hh : (P7++[3,7,7,7])++[5]=X 7++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c7 := exitCarry P7 (lowInAt r 7)
  have hc7 : c7≤1 := exit_bound P7 (lowInAt r 7) (lowInAt_le r 7) (by
    intro a ha
    apply h7.1 a
    change a ∈ X 7
    rw [hs7]
    exact List.mem_append_left [3,7,7,7] ha)
  have hcrop := (EightBulkOuterTail.first_crop_outer_tail r
    (R 7) (R 8) (R 9) h7 h8).2.2.2
  change NeutralRunInverse.aligned (X 7) (lowInAt r 7) 0++[10]=
    [vPrevAt r 7]++X 8 at hcrop
  rw [hs7,aligned_append] at hcrop
  change (NeutralRunInverse.aligned P7 (lowInAt r 7) 0++
    NeutralRunInverse.aligned [3,7,7,7] c7 0)++[10]=
      [vPrevAt r 7]++X 8 at hcrop
  rw [aligned_seven c7 hc7] at hcrop
  have hex8 : ∃ P8, X 8=P8++[6+c7,14,14,14,10] := by
    cases hp : NeutralRunInverse.aligned P7 (lowInAt r 7) 0 with
    | nil =>
        rw [hp] at hcrop
        have hl := congrArg List.length hcrop
        simp only [X,List.length_append,List.length_cons,List.length_nil,
          wordAt_length] at hl
        omega
    | cons v P8 =>
        rw [hp] at hcrop
        refine ⟨P8,?_⟩
        have hh := congrArg List.tail hcrop
        simpa only [List.cons_append,List.tail_cons,List.append_assoc,
          List.nil_append] using hh.symm
  obtain ⟨P8,hs8⟩ := hex8
  let c8 := exitCarry P8 (lowInAt r 8)
  have hc8 : c8≤1 := exit_bound P8 (lowInAt r 8) (lowInAt_le r 8) (by
    intro a ha
    apply h8.1 a
    change a ∈ X 8
    rw [hs8]
    exact List.mem_append_left [6+c7,14,14,14,10] ha)
  have hw8 := existingCorridorAdvanceWindow8 r (X 8) (X 9) h8
  rw [hs8] at hw8
  obtain ⟨P9,hP9⟩ := even_window_split P8 [14,14,14,10] (6+c7)
    (lowInAt r 8) 0 4 (highAAt r 8)
  have hs9 : X 9=P9++[11+c7,10,10,6] := by
    have he := hP9.symm.trans (by simpa only [Nat.zero_add] using hw8)
    change P9++evenTail [6+c7,14,14,14,10] c8 0 4=X 9++[5] at he
    rw [even_eight c7 c8 hc7 hc8] at he
    have hh : (P9++[11+c7,10,10,6])++[5]=X 9++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c9 := exitCarry P9 (lowInAt r 9)
  have hc9 : c9≤1 := exit_bound P9 (lowInAt r 9) (lowInAt_le r 9) (by
    intro a ha
    apply h9.1 a
    change a ∈ X 9
    rw [hs9]
    exact List.mem_append_left [11+c7,10,10,6] ha)
  let u := (11+c7+c9)%10+(11+c7+1)%10
  have hw9 := existingCorridorAdvanceWindow9 r (X 9) (X 10) h9
  rw [hs9] at hw9
  obtain ⟨P10,hP10⟩ := odd_window_split P9 [11+c7,10,10,6]
    (lowInAt r 9) 5
  have hs10 : X 10=P10++[u,2,1,13] := by
    have he := hP10.symm.trans hw9
    change P10++oddTail [11+c7,10,10,6] c9 5=X 10++[10] at he
    rw [odd_nine c7 c9 hc7 hc9] at he
    have hh : (P10++[u,2,1,13])++[10]=X 10++[10] := by
      simpa only [u,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have h10 := hsteps 10 (by decide) (by decide)
  change Accept (rightFrameAtCut r 10) (X 10) (X 11) at h10
  rw [hs10] at h10
  have hbad := (EightBulkCorridorMiddle.phase10_one_thirteen r (P10++[u]) 2
    (X 11) (X 12) (X 13) (X 14) (X 15)
    (by simpa only [List.append_assoc,List.singleton_append] using h10)
    (hsteps 11 (by decide) (by decide))
    (hsteps 12 (by decide) (by decide))
    (hsteps 13 (by decide) (by decide))
    (hsteps 14 (by decide) (by decide))).1
  exact (by decide : ¬(2:Nat)∈[1,3,5,10,12,14]) hbad

private theorem even_four_base (c : Nat) (hc : c≤1) :
    evenTail [9,5,6,14,10] c 0 4=[14+c,11,11,6,5] := by
  have hd : (9+c)/10=c := by omega
  have hm : (5+c)%10=5+c := Nat.mod_eq_of_lt (by omega)
  have hd' : (5+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hs : 5+c+9=14+c := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hd',hs]

private theorem even_four_extended (w c : Nat) (hq : (w+c)/10=1) :
    evenTail [w,9,5,6,14,10] c 0 4=[w%10,15,11,11,6,5] := by
  simp [evenTail,digits,exitCarry,hq]

private theorem forced_nine (w c : Nat) (hw : w≤18) (hc : c≤1)
    (hq : (w%10+c)/10=1) : w=9 ∧ c=1 := by
  have hm := Nat.mod_lt w (by decide : 0<10)
  omega

private theorem returning_fifteen_pair_impossible
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : word 0++R 0=P++[a,15,9,0,1,1,4]) : False := by
  obtain ⟨_,_,Q3,Q5,_,_,hs3,hc3,hs5,hc5⟩ :=
    EightBulkFifteenPredecessors.returning_full_fifteen_corridor
      k R hk h P a hroot
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  change X 3=Q3++[9,2,3,7,5] at hs3
  change X 5=Q5++[15,11,11,6] at hs5
  have hw3 := hW.window3
  rw [hs3] at hw3
  obtain ⟨Q4,hQ4⟩ := odd_window_split Q3 [9,2,3,7,5] (C 3) 2
  have hs4 : X 4=Q4++[9,5,6,14,10] := by
    have he := hQ4.symm.trans hw3
    change Q4++oddTail [9,2,3,7,5] (exitCarry Q3 0) 2=X 4++[4] at he
    rw [hc3] at he
    have ht : oddTail [9,2,3,7,5] 1 2=[9,5,6,14,10,4] := by decide
    rw [ht] at he
    have hh : (Q4++[9,5,6,14,10])++[4]=X 4++[4] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c := exitCarry Q4 (C 4)
  have hc : c≤1 := exit_bound Q4 (C 4) (hW.low_binary 4 (by decide)) (by
    intro z hz
    apply hW.source_bounded 4 (by decide) z
    rw [hs4]
    exact List.mem_append_left [9,5,6,14,10] hz)
  have hw4 := hW.window4
  rw [hs4] at hw4
  obtain ⟨V5,hV5⟩ := even_window_split Q4 [5,6,14,10] 9 (C 4) 0 4 9
  have hs5' : X 5=V5++[14+c,11,11,6] := by
    have he := hV5.symm.trans hw4
    change V5++evenTail [9,5,6,14,10] c 0 4=X 5++[5] at he
    rw [even_four_base c hc] at he
    have hh : (V5++[14+c,11,11,6])++[5]=X 5++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hc1 : c=1 := by
    have he : (Q5++[15])++[11,11,6]=(V5++[14+c])++[11,11,6] := by
      simpa only [List.append_assoc,List.singleton_append] using hs5.symm.trans hs5'
    have hl := congrArg (fun L : List Nat => L.getLastD 0)
      (List.append_cancel_right he)
    have hh : 15=14+c := by
      simpa only [List.getLastD_concat] using hl
    omega
  have hlen : (word 4).length=8 := by
    change (wordAt 0 4).length=8
    exact wordAt_length 0 4
  have hQne : Q4≠[] := by
    intro hz
    have hl := congrArg List.length hs4
    simp only [X,hz,List.length_append,List.length_cons,List.length_nil,hlen] at hl
    omega
  rcases List.eq_nil_or_concat Q4 with hz|⟨P4,w,hP4⟩
  · exact False.elim (hQne hz)
  · rw [List.concat_eq_append] at hP4
    have hs4' : X 4=P4++[w,9,5,6,14,10] := by
      simpa only [hP4,List.append_assoc,List.singleton_append] using hs4
    have hw : w≤18 := hW.source_bounded 4 (by decide) w (by rw [hs4']; simp)
    let c4 := exitCarry P4 (C 4)
    have hc4 : c4≤1 := exit_bound P4 (C 4) (hW.low_binary 4 (by decide)) (by
      intro z hz
      apply hW.source_bounded 4 (by decide) z
      rw [hs4']
      exact List.mem_append_left [w,9,5,6,14,10] hz)
    have hq : (w+c4)/10=1 := by
      have hcopy : exitCarry Q4 (C 4)=1 := hc1
      rw [hP4,exit_append] at hcopy
      simpa only [exitCarry,c4] using hcopy
    have hw4' := hW.window4
    rw [hs4'] at hw4'
    obtain ⟨P5,hP5⟩ := even_window_split P4 [9,5,6,14,10] w (C 4) 0 4 9
    have hs5ext : X 5=P5++[w%10,15,11,11,6] := by
      have he := hP5.symm.trans hw4'
      change P5++evenTail [w,9,5,6,14,10] c4 0 4=X 5++[5] at he
      rw [even_four_extended w c4 hq] at he
      have hh : (P5++[w%10,15,11,11,6])++[5]=X 5++[5] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hp5 : Q5=P5++[w%10] := by
      have he : Q5++[15,11,11,6]=(P5++[w%10])++[15,11,11,6] := by
        simpa only [List.append_assoc,List.singleton_append] using hs5.symm.trans hs5ext
      exact List.append_cancel_right he
    let c5 := exitCarry P5 (C 5)
    have hc5' : c5≤1 := exit_bound P5 (C 5) (hW.low_binary 5 (by decide)) (by
      intro z hz
      apply hW.source_bounded 5 (by decide) z
      rw [hs5ext]
      exact List.mem_append_left [w%10,15,11,11,6] hz)
    have hq5 : (w%10+c5)/10=1 := by
      rw [hp5,exit_append] at hc5
      simpa only [exitCarry,c5,C] using hc5
    obtain ⟨hw9,hc51⟩ := forced_nine w c5 hw hc5' hq5
    have hs5final : wordAt 0 5++R 5=P5++[9,15,11,11,6] := by
      simpa only [hw9,Nat.reduceMod] using hs5ext
    apply phase_five_nine_fifteen_impossible 0 R P5 hs5final
    · exact hc51
    · intro t _htlo hthi
      have hcut : rightFrameAtCut 0 t=rightFrameAt t := by
        simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
          using right_frame_time 0 t
      have hword : ∀ u, wordAt 0 u=word u := by
        intro u
        simpa only [cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero]
          using wordAt_time 0 u
      simpa only [hcut,hword] using
        (existingCorridorMiddleEdge k R hk h t (by omega))

/-- No arbitrary-prefix full root can end[15,9,0,1,1,4] under the original
positive304*k return. The retained physical collar supplies its predecessor. -/
theorem returning_full_not_fifteen_tail
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : word 0++R 0=P++[15,9,0,1,1,4]) : False := by
  have hlen : (word 0).length=8 := by decide
  have hPne : P≠[] := by
    intro hz
    have hl := congrArg List.length hroot
    simp only [hz,List.length_append,List.length_cons,List.length_nil,hlen] at hl
    omega
  rcases List.eq_nil_or_concat P with hz|⟨Q,a,hP⟩
  · exact False.elim (hPne hz)
  · rw [List.concat_eq_append] at hP
    apply returning_fifteen_pair_impossible k R hk h Q a
    simpa only [hP,List.append_assoc,List.singleton_append] using hroot

/-- Free-cap form; the complete original bulk is retained in the prefix. -/
theorem returning_cap_not_fifteen_tail
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[15,9,0,1,1,4]) : False := by
  apply returning_full_not_fifteen_tail k R hk h (word 0++P)
  simp only [hroot,List.append_assoc]

#print axioms phase_five_nine_fifteen_impossible
#print axioms returning_full_not_fifteen_tail
#print axioms returning_cap_not_fifteen_tail
end NeutralNineCap.EightBulkFifteenTail
