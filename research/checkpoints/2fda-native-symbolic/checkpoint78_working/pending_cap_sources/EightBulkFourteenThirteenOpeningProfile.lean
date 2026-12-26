import P196.NeutralNineCap.EightBulkSixElevenSmallCarryRecurrence
import P196.NeutralNineCap.EightBulkPhaseThreeCarryDigits
import P196.UniformCapGluing.Core

/-! Exact first-window, intermediate-prefix and carry data for the
remaining original(14,13) pair. Neither phase3 carry is discarded. -/
namespace NeutralNineCap.EightBulkFourteenThirteenOpeningProfile
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def OpeningProfile (R : Nat → List Nat) (P : List Nat) : Prop :=
  ∃ U1 U2 T Q5 Q7 Q8 P9 : List Nat, ∃ j : Nat,
    j≤1 ∧
    word 1++R 1=U1++[9,10,8,3,6,10,10,6,5] ∧ exitCarry U1 0=1 ∧
    U1=window P 1 1 [4+exitCarry P 1] [9] [] ∧
    word 2++R 2=U2++[0,1,17,6,13,1,1,13,10] ∧ U2=aligned U1 0 1 ∧
    word 3++R 3=T++[1,9,14,10,5,2,5,5] ∧ exitCarry T 0=j ∧
    T=window U2 1 0 [exitCarry U2 1] [9] [] ∧
    word 5++R 5=Q5++[12+j,18,10,3,6,5,2] ∧ exitCarry Q5 0=0 ∧
    word 7++R 7=Q7++[14+2*j,10,8,10,4,5] ∧ exitCarry Q7 (lowInAt 0 7)=1 ∧
    word 8++R 8=Q8++[10+4*j,1,18,0,9,10,10] ∧
    word 9++R 9=P9++[2+4*j,10,9,10,0,2] ∧ exitCarry P9 (lowInAt 0 9)=j

private theorem prefix_bound (X : Nat → List Nat) (C J : Nat → Nat)
    (h : OpeningWindows X C J) (t : Nat) (ht : t<7)
    (P S : List Nat) (hs : X t=P++S) : exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (fun a ha => by
    apply h.source_bounded t ht a
    rw [hs]
    exact List.mem_append_left S ha)

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem time_bounds (k t : Nat) (hk : 0<k) (ht : t<27) :
    t<304*k ∧ t+1<304*k := by omega

private theorem actual_edge27 (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<27) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have hb := time_bounds k t hk ht
  have he := h t hb.1
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt hb.2
  simpa only [hm,existingEightTailWordNext] using he

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private def second (c : Nat) : Nat := 9*(1-c)
private def third (c d : Nat) : Nat := if c=0 then 9+d else 1

private theorem root_image (c : Nat) (hc : c≤1) :
    evenTail [14,13,6,11,10,5,5,5,1,4] c 1 0=
      [9,10,8,3,6,10,10,6,5,5] := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem image1 (c : Nat) (hc : c≤1) :
    oddTail [9,10,8,3,6,10,10,6,5] c 5=
      [second c,c,17,6,13,1,1,13,10,10] := by
  rcases bit c hc with rfl|rfl <;> rfl

private theorem image2 (c d : Nat) (hc : c≤1) (hd : d≤1) :
    evenTail [second c,c,17,6,13,1,1,13,10] d 1 0=
      [third c d,8+c,14,10,5,2,5,5,2] := by
  rcases bit c hc with rfl|rfl <;> rcases bit d hd with rfl|rfl <;> rfl

private theorem carry_one (c : Nat) (h : 8+c=9) : c=1 := by omega

private theorem full_first_window (P : List Nat) (hc : exitCarry P 1≤1) :
    window (P++[14,13,6,11,10,5,5,5,1,4]) 1 1
      [exitCarry (P++[14,13,6,11,10,5,5,5,1,4]) 1] [9] [] =
      window P 1 1 [4+exitCarry P 1] [9] []++[9,10,8,3,6,10,10,6,5,5] := by
  have hx : exitCarry (P++[14,13,6,11,10,5,5,5,1,4]) 1=0 := by
    rcases bit (exitCarry P 1) hc with he|he <;> simp [exit_append,he,exitCarry]
  have hlo : digits (P++[14,13,6,11,10,5,5,5,1,4]) 1=
      digits P 1++[4+exitCarry P 1,4,7,1,1,6,5,5,1,4] := by
    rcases bit (exitCarry P 1) hc with he|he <;> simp [digits_append,he,digits]
  have hhi : (digits (P++[14,13,6,11,10,5,5,5,1,4]).reverse 1).reverse=
      (digits P.reverse 1).reverse++[5,3,7,2,0,5,5,5,1,5] := by
    simp [List.reverse_append,digits_append,exitCarry,digits]
  have hz := N76UniformCapGluing.zip_uniform_join
    (digits P 1++[4+exitCarry P 1]) ([9]++(digits P.reverse 1).reverse)
    [4,7,1,1,6,5,5,1,4,0] [5,3,7,2,0,5,5,5,1,5] 0 0
    (by simp [digits_length,Nat.add_comm])
  have hz' : List.zipWith (·+·)
      (digits P 1++[4+exitCarry P 1,4,7,1,1,6,5,5,1,4,0])
      ([9]++((digits P.reverse 1).reverse++[5,3,7,2,0,5,5,5,1,5])) =
      window P 1 1 [4+exitCarry P 1] [9] []++[9,10,8,3,6,10,10,6,5,5] := by
    simpa [window,List.append_assoc] using hz
  simpa only [window,hx,hlo,hhi,List.append_nil,
    List.append_assoc,List.cons_append,List.nil_append] using hz'

private theorem full_odd_window (P : List Nat) (l : Nat) (hc : exitCarry P l=1) :
    window (P++[9,10,8,3,6,10,10,6,5]) l 0
      [5+exitCarry (P++[9,10,8,3,6,10,10,6,5]) l] [] [5] =
      aligned P l 1++[0,1,17,6,13,1,1,13,10,10] := by
  rw [odd_window,aligned_append,exit_append]
  simp [hc,NeutralRunInverse.aligned,digits,exitCarry,List.append_assoc]

private theorem full_second_window (P : List Nat) (l : Nat) (hc : exitCarry P l≤1) :
    window (P++[0,1,17,6,13,1,1,13,10]) l 1
      [exitCarry (P++[0,1,17,6,13,1,1,13,10]) l] [9] [] =
      window P l 0 [exitCarry P l] [9] []++[1,9,14,10,5,2,5,5,2] := by
  have hx : exitCarry (P++[0,1,17,6,13,1,1,13,10]) l=1 := by
    rcases bit (exitCarry P l) hc with he|he <;> simp [exit_append,he,exitCarry]
  have hlo : digits (P++[0,1,17,6,13,1,1,13,10]) l=
      digits P l++[exitCarry P l,1,7,7,3,2,1,3,1] := by
    rcases bit (exitCarry P l) hc with he|he <;> simp [digits_append,he,digits]
  have hhi : (digits (P++[0,1,17,6,13,1,1,13,10]).reverse 1).reverse=
      (digits P.reverse 0).reverse++[0,2,7,7,3,1,2,4,1] := by
    simp [List.reverse_append,digits_append,exitCarry,digits]
  have hz := N76UniformCapGluing.zip_uniform_join
    (digits P l++[exitCarry P l]) ([9]++(digits P.reverse 0).reverse)
    [1,7,7,3,2,1,3,1,1] [0,2,7,7,3,1,2,4,1] 0 0
    (by simp [digits_length,Nat.add_comm])
  have hz' : List.zipWith (·+·)
      (digits P l++[exitCarry P l,1,7,7,3,2,1,3,1,1])
      ([9]++((digits P.reverse 0).reverse++[0,2,7,7,3,1,2,4,1])) =
      window P l 0 [exitCarry P l] [9] []++[1,9,14,10,5,2,5,5,2] := by
    simpa [window,List.append_assoc] using hz
  simpa only [window,hx,hlo,hhi,List.append_nil,
    List.append_assoc,List.cons_append,List.nil_append] using hz'


private theorem first_three_rows
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (P P3 : List Nat)
    (hroot : X 0=P++[14,13,6,11,10,5,5,5,1,4])
    (hknown3 : X 3=P3++[9,14,10,5,2,5,5]) :
    ∃ U1 U2 T : List Nat,
      X 1=U1++[9,10,8,3,6,10,10,6,5] ∧ exitCarry U1 (C 1)=1 ∧
      X 2=U2++[0,1,17,6,13,1,1,13,10] ∧
      X 3=T++[1,9,14,10,5,2,5,5] := by
  let d := exitCarry P (C 0)
  have hd : d≤1 := prefix_bound X C J hW 0 (by decide)
    P [14,13,6,11,10,5,5,5,1,4] hroot
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨U1,hU1⟩ := even_window_split P [13,6,11,10,5,5,5,1,4] 14 (C 0) 1 0 (J 0)
  simp only [Nat.zero_add] at hU1
  have hX1 : X 1=U1++[9,10,8,3,6,10,10,6,5] := by
    have hh := hU1.symm.trans hw0
    change U1++evenTail [14,13,6,11,10,5,5,5,1,4] d 1 0=X 1++[5] at hh
    rw [root_image d hd] at hh
    have he : (U1++[9,10,8,3,6,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c := exitCarry U1 (C 1)
  have hc : c≤1 := prefix_bound X C J hW 1 (by decide)
    U1 [9,10,8,3,6,10,10,6,5] hX1
  have hw1 := hW.window1
  rw [hX1] at hw1
  obtain ⟨U2,hU2⟩ := odd_window_split U1 [9,10,8,3,6,10,10,6,5] (C 1) 5
  have hX2 : X 2=U2++[second c,c,17,6,13,1,1,13,10] := by
    have hh := hU2.symm.trans hw1
    change U2++oddTail [9,10,8,3,6,10,10,6,5] c 5=X 2++[10] at hh
    rw [image1 c hc] at hh
    have he : (U2++[second c,c,17,6,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c2 := exitCarry U2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C J hW 2 (by decide)
    U2 [second c,c,17,6,13,1,1,13,10] hX2
  have hw2 := hW.window2
  rw [hX2] at hw2
  obtain ⟨T,hT⟩ := even_window_split U2 [c,17,6,13,1,1,13,10] (second c)
    (C 2) 1 0 (J 2)
  simp only [Nat.zero_add] at hT
  have hX3 : X 3=T++[third c c2,8+c,14,10,5,2,5,5] := by
    have hh := hT.symm.trans hw2
    change T++evenTail [second c,c,17,6,13,1,1,13,10] c2 1 0=X 3++[2] at hh
    rw [image2 c c2 hc hc2] at hh
    have he : (T++[third c c2,8+c,14,10,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  have hsame : (T++[third c c2])++[8+c]=P3++[9] := by
    have hh : ((T++[third c c2])++[8+c])++[14,10,5,2,5,5]=
        (P3++[9])++[14,10,5,2,5,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hX3.symm.trans hknown3
    exact List.append_cancel_right hh
  have hc1 : c=1 := carry_one c (last_cell_eq (T++[third c c2]) P3 (8+c) 9 hsame)
  refine ⟨U1,U2,T,hX1,hc1,?_,?_⟩
  · simpa [hc1,second] using hX2
  · simpa [hc1,third] using hX3

/-- The same first-three-row prefixes retain the phase3 carry and its
actual phase5/phase7 digit carries. Both values of j remain possible. -/
theorem returning_full_fourteen_thirteen_opening_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[14,13,6,11,10,5,5,5,1,4]) :
    OpeningProfile R P := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hroot6 : word 0++R 0=(P++[14,13])++[6,11,10,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨P3,P9,_P15,j,h3,_hc3,hj,_h15,_hc15,_hlate,_hcor,hrec⟩ :=
    EightBulkSixElevenSmallCarryRecurrence.returning_full_six_eleven_small_carry_recurrence
      k R hk h (P++[14,13]) hroot6
  obtain ⟨U1,U2,T,hX1,hc1,hX2,hX3⟩ :=
    first_three_rows X C (fun _ => 9) hW P P3 hroot h3
  have hPbound : exitCarry P 1≤1 := prefix_bound X C (fun _ => 9) hW 0 (by decide)
    P [14,13,6,11,10,5,5,5,1,4] hroot
  have hU1exact : U1=window P 1 1 [4+exitCarry P 1] [9] [] := by
    have hw := hW.window0
    change window (X 0) 1 1 [exitCarry (X 0) 1] [9] []=X 1++[5] at hw
    rw [hroot,full_first_window P hPbound,hX1] at hw
    have hh : (window P 1 1 [4+exitCarry P 1] [9] [])++[9,10,8,3,6,10,10,6,5,5]=
        U1++[9,10,8,3,6,10,10,6,5,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hw
    exact (List.append_cancel_right hh).symm
  have hU2exact : U2=aligned U1 0 1 := by
    have hw := hW.window1
    change window (X 1) 0 0 [5+exitCarry (X 1) 0] [] [5]=X 2++[10] at hw
    rw [hX1,full_odd_window U1 0 hc1,hX2] at hw
    have hh : (aligned U1 0 1)++[0,1,17,6,13,1,1,13,10,10]=
        U2++[0,1,17,6,13,1,1,13,10,10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hw
    exact (List.append_cancel_right hh).symm
  have hU2bound : exitCarry U2 1≤1 := prefix_bound X C (fun _ => 9) hW 2 (by decide)
    U2 [0,1,17,6,13,1,1,13,10] hX2
  have hTexact : T=window U2 1 0 [exitCarry U2 1] [9] [] := by
    have hw := hW.window2
    change window (X 2) 1 1 [exitCarry (X 2) 1] [9] []=X 3++[2] at hw
    rw [hX2,full_second_window U2 1 hU2bound,hX3] at hw
    have hh : (window U2 1 0 [exitCarry U2 1] [9] [])++[1,9,14,10,5,2,5,5,2]=
        T++[1,9,14,10,5,2,5,5,2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hw
    exact (List.append_cancel_right hh).symm
  have hsteps : ∀ t, 5≤t → t<9 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t) (wordAt 0 (t+1)++R (t+1)) := by
    intro t _ht ht
    simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      actual_edge27 k R hk h t (Nat.lt_trans ht (by decide : 9<27))
  obtain ⟨Q3,Q5,_Q6,Q7,Q8,a,hP3,_ha,hQ3carry,h5,hc5,_h6,h7,hc7,h8⟩ :=
    EightBulkPhaseThreeCarryDigits.phase3_carry_digits 0 R P3 P9 j hj hrec hsteps
  have hsame3 : Q3++[a]=T++[1] := by
    have hh : (Q3++[a])++[9,14,10,5,2,5,5]=(T++[1])++[9,14,10,5,2,5,5] := by
      have hs : X 3=(Q3++[a])++[9,14,10,5,2,5,5] := by
        simpa only [X,hP3] using h3
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs.symm.trans hX3
    exact List.append_cancel_right hh
  have ha1 : a=1 := last_cell_eq Q3 T a 1 hsame3
  have hQ3 : Q3=T := by
    rw [ha1] at hsame3
    exact List.append_cancel_right hsame3
  have hTcarry : exitCarry T 0=j := by
    change exitCarry Q3 0=j at hQ3carry
    simpa only [hQ3] using hQ3carry
  have hrow5 : X 5=Q5++[12+j,18,10,3,6,5,2] := by
    simpa only [X,ha1,Nat.reduceMul,Nat.reduceAdd,wordAt_time,cutShift,
      Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h5
  have hcarry5 : exitCarry Q5 0=0 := by
    change exitCarry Q5 0=a/2 at hc5
    simpa only [ha1,Nat.reduceDiv] using hc5
  have hrow7 : X 7=Q7++[14+2*j,10,8,10,4,5] := by
    simpa only [X,ha1,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,wordAt_time,cutShift,
      Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h7
  have hcarry7 : exitCarry Q7 (lowInAt 0 7)=1 := by
    simpa only [ha1,Nat.reduceMod] using hc7
  have hrow8 : X 8=Q8++[10+4*j,1,18,0,9,10,10] := by
    simpa only [X,ha1,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd,wordAt_time,cutShift,
      Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h8
  obtain ⟨_O3,_O4,_O5,_O6,_O7,_O8,_a,_F,_G,_H,_I,_V,_hP3old,_haold,_hc3old,
    _h4old,_hq4old,_h5old,_hq5old,_h6old,_h7old,_hq7old,_hcrop7,_h8old,h9old,
    hc9old,_hF,_hG,_hH,_hI,_hV,_hIoptions⟩ := hrec
  have hrow9 : X 9=P9++[2+4*j,10,9,10,0,2] := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h9old
  exact ⟨U1,U2,T,Q5,Q7,Q8,P9,j,hj,hX1,hc1,hU1exact,hX2,hU2exact,hX3,hTcarry,
    hTexact,hrow5,hcarry5,hrow7,hcarry7,hrow8,hrow9,hc9old⟩

theorem returning_cap_fourteen_thirteen_opening_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[14,13,6,11,10,5,5,5,1,4]) :
    OpeningProfile R (word 0++P) := by
  have hfull : word 0++R 0=(word 0++P)++[14,13,6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_fourteen_thirteen_opening_profile k R hk h (word 0++P) hfull

#print axioms returning_full_fourteen_thirteen_opening_profile
#print axioms returning_cap_fourteen_thirteen_opening_profile
end NeutralNineCap.EightBulkFourteenThirteenOpeningProfile
