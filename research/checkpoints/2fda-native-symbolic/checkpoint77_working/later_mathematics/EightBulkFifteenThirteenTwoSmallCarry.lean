import P196.NeutralNineCap.EightBulkFifteenThirteenZeroNine
import P196.NeutralNineCap.EightBulkPhaseThreeTwoSmallCarry

/-! The original (15,13) root retains the new phase3 incoming carry1
together with its actual preceding three rows and the zero-or-nine split. -/
namespace NeutralNineCap.EightBulkFifteenThirteenTwoSmallCarry
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def first (p : Nat) : Nat := if p=0 then 6 else 5
def second (p c : Nat) : Nat := 2*first p+c+1
def third (p c : Nat) : Nat := second p c-8

def OpeningProfile (R : Nat → List Nat) (P : List Nat) : Prop :=
  ∃ Q U1 U2 T : List Nat, ∃ p c : Nat,
    P=Q++[p] ∧ bounded Q ∧ (p=0 ∨ p=9) ∧
    exitCarry P 1=0 ∧ (p=9 → exitCarry Q 1=0) ∧ c≤1 ∧
    word 1++R 1=U1++[first p,10,10,8,3,6,10,10,6,5] ∧
    exitCarry U1 0=c ∧
    word 2++R 2=U2++[second p c,1,1,17,6,13,1,1,13,10] ∧
    word 3++R 3=T++[third p c,2,9,14,10,5,2,5,5] ∧
    3≤third p c ∧ third p c≤6 ∧ exitCarry T 0=1

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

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

private theorem image0 (p d : Nat) (hp : p=0 ∨ p=9) (hd : d≤1)
    (h9 : p=9 → d=0) :
    evenTail [p,15,13,6,11,10,5,5,5,1,4] d 1 0=
      [first p,10,10,8,3,6,10,10,6,5,5] := by
  rcases hp with rfl|rfl
  · rcases bit d hd with rfl|rfl <;> rfl
  · have hd0 := h9 rfl
    rw [hd0]
    rfl

private theorem first_options (p : Nat) (hp : p=0 ∨ p=9) :
    first p=5 ∨ first p=6 := by
  rcases hp with rfl|rfl <;> decide

private theorem image1 (p c : Nat) (hp : p=0 ∨ p=9) (hc : c≤1) :
    oddTail [first p,10,10,8,3,6,10,10,6,5] c 5=
      [second p c,1,1,17,6,13,1,1,13,10,10] := by
  rcases hp with rfl|rfl <;> rcases bit c hc with rfl|rfl <;> rfl

private theorem image2 (p c d : Nat) (hp : p=0 ∨ p=9) (hc : c≤1) (hd : d≤1) :
    evenTail [second p c,1,1,17,6,13,1,1,13,10] d 1 0=
      [third p c,2,9,14,10,5,2,5,5,2] := by
  rcases hp with rfl|rfl <;> rcases bit c hc with rfl|rfl <;>
    rcases bit d hd with rfl|rfl <;> rfl

private theorem third_bounds (p c : Nat) (hp : p=0 ∨ p=9) (hc : c≤1) :
    3≤third p c ∧ third p c≤6 := by
  rcases hp with rfl|rfl <;> rcases bit c hc with rfl|rfl <;> decide

private theorem small_exit_zero (a c : Nat) (ha : a≤6) (hc : c≤1) :
    (a+c)/10=0 := Nat.div_eq_of_lt (by omega)

private theorem prefix8_nonempty (Rs Q : List Nat)
    (h : wordAt 0 8++Rs=Q++[1,1,18,0,9,10,10]) : Q≠[] := by
  intro hq
  have hl := congrArg List.length h
  simp only [hq,List.length_append,List.length_cons,List.length_nil,
    wordAt_length,Nat.zero_add,Nat.add_zero,Nat.reduceAdd] at hl
  omega

private theorem phase_zero_to_three
    (X : Nat → List Nat) (C J : Nat → Nat) (hW : OpeningWindows X C J)
    (Q : List Nat) (p : Nat) (hp : p=0 ∨ p=9)
    (h9 : p=9 → exitCarry Q (C 0)=0)
    (hroot : X 0=Q++[p,15,13,6,11,10,5,5,5,1,4]) :
    ∃ U1 U2 T : List Nat, ∃ c : Nat, c≤1 ∧
      X 1=U1++[first p,10,10,8,3,6,10,10,6,5] ∧
      exitCarry U1 (C 1)=c ∧
      X 2=U2++[second p c,1,1,17,6,13,1,1,13,10] ∧
      X 3=T++[third p c,2,9,14,10,5,2,5,5] := by
  let d := exitCarry Q (C 0)
  have hd : d≤1 := prefix_bound X C J hW 0 (by decide)
    Q [p,15,13,6,11,10,5,5,5,1,4] hroot
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨U1,hU1⟩ := even_window_split Q [15,13,6,11,10,5,5,5,1,4] p (C 0) 1 0 (J 0)
  simp only [Nat.zero_add] at hU1
  have hX1 : X 1=U1++[first p,10,10,8,3,6,10,10,6,5] := by
    have hh := hU1.symm.trans hw0
    change U1++evenTail [p,15,13,6,11,10,5,5,5,1,4] d 1 0=X 1++[5] at hh
    rw [image0 p d hp hd h9] at hh
    have he : (U1++[first p,10,10,8,3,6,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c := exitCarry U1 (C 1)
  have hc : c≤1 := prefix_bound X C J hW 1 (by decide)
    U1 [first p,10,10,8,3,6,10,10,6,5] hX1
  have hw1 := hW.window1
  rw [hX1] at hw1
  obtain ⟨U2,hU2⟩ := odd_window_split U1 [first p,10,10,8,3,6,10,10,6,5] (C 1) 5
  have hX2 : X 2=U2++[second p c,1,1,17,6,13,1,1,13,10] := by
    have hh := hU2.symm.trans hw1
    change U2++oddTail [first p,10,10,8,3,6,10,10,6,5] c 5=X 2++[10] at hh
    rw [image1 p c hp hc] at hh
    have he : (U2++[second p c,1,1,17,6,13,1,1,13,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  let c2 := exitCarry U2 (C 2)
  have hc2 : c2≤1 := prefix_bound X C J hW 2 (by decide)
    U2 [second p c,1,1,17,6,13,1,1,13,10] hX2
  have hw2 := hW.window2
  rw [hX2] at hw2
  obtain ⟨T,hT⟩ := even_window_split U2 [1,1,17,6,13,1,1,13,10] (second p c)
    (C 2) 1 0 (J 2)
  simp only [Nat.zero_add] at hT
  have hX3 : X 3=T++[third p c,2,9,14,10,5,2,5,5] := by
    have hh := hT.symm.trans hw2
    change T++evenTail [second p c,1,1,17,6,13,1,1,13,10] c2 1 0=X 3++[2] at hh
    rw [image2 p c c2 hp hc hc2] at hh
    have he : (T++[third p c,2,9,14,10,5,2,5,5])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right he).symm
  exact ⟨U1,U2,T,c,hc,hX1,rfl,hX2,hX3⟩

/-- The original full return forces carry1 at the same extended phase3 prefix. -/
theorem returning_full_fifteen_thirteen_two_small_carry
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[15,13,6,11,10,5,5,5,1,4]) :
    OpeningProfile R P := by
  obtain ⟨Q,p,hPQ,hQb,hp,hPzero,hp9⟩ :=
    EightBulkFifteenThirteenZeroNine.returning_full_fifteen_thirteen_zero_nine k R hk h P hroot
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hX0 : X 0=Q++[p,15,13,6,11,10,5,5,5,1,4] := by
    simpa only [X,hPQ,List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨U1,U2,T,c,hc,hX1,hc1,hX2,hX3⟩ :=
    phase_zero_to_three X C (fun _ => 9) hW Q p hp hp9 hX0
  have ha := third_bounds p c hp hc
  have hroot6 : word 0++R 0=(P++[15,13])++[6,11,10,5,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨P3,P9,_P15,j,h3,_hc3,hj,_h15,_hc15,_hlate,hcor,hrec⟩ :=
    EightBulkSixElevenSmallCarryRecurrence.returning_full_six_eleven_small_carry_recurrence
      k R hk h (P++[15,13]) hroot6
  have hsteps : ∀ t, 5≤t → t<9 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t) (wordAt 0 (t+1)++R (t+1)) := by
    intro t _ht ht
    simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      actual_edge27 k R hk h t (Nat.lt_trans ht (by decide : 9<27))
  obtain ⟨Q3,Q5,_Q6,Q7,Q8,b,hP3,_hb,hQ3carry,h5,hc5,_h6,h7,hc7,h8⟩ :=
    EightBulkPhaseThreeCarryDigits.phase3_carry_digits 0 R P3 P9 j hj hrec hsteps
  have hsame3 : Q3++[b]=(T++[third p c])++[2] := by
    have hh : (Q3++[b])++[9,14,10,5,2,5,5]=
        ((T++[third p c])++[2])++[9,14,10,5,2,5,5] := by
      have hs : X 3=(Q3++[b])++[9,14,10,5,2,5,5] := by
        simpa only [X,hP3] using h3
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs.symm.trans hX3
    exact List.append_cancel_right hh
  have hb2 : b=2 := last_cell_eq Q3 (T++[third p c]) b 2 hsame3
  have hQ3same : Q3=T++[third p c] := by
    have hh : Q3++[2]=(T++[third p c])++[2] := by simpa only [hb2] using hsame3
    exact List.append_cancel_right hh
  have hcT : exitCarry T 0≤1 := prefix_bound X C (fun _ => 9) hW 3 (by decide)
    T [third p c,2,9,14,10,5,2,5,5] hX3
  have hj0 : j=0 := by
    have hh := hQ3carry
    change exitCarry Q3 0=j at hh
    rw [hQ3same,exit_append] at hh
    change (third p c+exitCarry T 0)/10=j at hh
    exact hh.symm.trans (small_exit_zero (third p c) (exitCarry T 0) ha.2 hcT)
  have hrow5 : X 5=Q5++[14,18,10,3,6,5,2] := by
    simpa only [X,hb2,hj0,Nat.reduceMul,Nat.reduceAdd,wordAt_time,cutShift,
      Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h5
  have hcarry5 : exitCarry Q5 (C 5)=1 := by
    change exitCarry Q5 0=1
    change exitCarry Q5 0=b/2 at hc5
    simpa only [hb2,Nat.reduceDiv] using hc5
  have hrow7cut : wordAt 0 7++R 7=Q7++[10,10,8,10,4,5] := by
    simpa only [hb2,hj0,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd] using h7
  have hcarry7 : exitCarry Q7 (lowInAt 0 7)=0 := by
    simpa only [hb2,Nat.reduceMod] using hc7
  have hrow8cut : wordAt 0 8++R 8=Q8++[1,1,18,0,9,10,10] := by
    simpa only [hb2,hj0,Nat.reduceMod,Nat.reduceMul,Nat.reduceAdd] using h8
  obtain ⟨_O3,_O4,_O5,_O6,O7,O8,_a,_F,_G,_H,I,V,_hP3old,_haold,_hc3old,
    _h4old,_hq4old,_h5old,_hq5old,_h6old,h7old,_hq7old,hcrop7,h8old,h9old,
    _hc9old,_hF,_hG,_hH,_hI,_hV,_hIoptions⟩ := hrec
  have hsame7 : O7++[I]=Q7++[10] := by
    have hh : (O7++[I])++[10,8,10,4,5]=(Q7++[10])++[10,8,10,4,5] := by
      simpa only [List.append_assoc,List.singleton_append] using h7old.symm.trans hrow7cut
    exact List.append_cancel_right hh
  have hI10 : I=10 := last_cell_eq O7 Q7 I 10 hsame7
  have hO7 : O7=Q7 := by
    rw [hI10] at hsame7
    exact List.append_cancel_right hsame7
  have hsame8 : O8++[V]=Q8++[1] := by
    have hh : (O8++[V])++[1,18,0,9,10,10]=(Q8++[1])++[1,18,0,9,10,10] := by
      simpa only [List.append_assoc,List.singleton_append] using h8old.symm.trans hrow8cut
    exact List.append_cancel_right hh
  have hV1 : V=1 := last_cell_eq O8 Q8 V 1 hsame8
  have hO8 : O8=Q8 := by
    rw [hV1] at hsame8
    exact List.append_cancel_right hsame8
  have hcrop : aligned Q7 (lowInAt 0 7) 1=[vPrevAt 0 7]++Q8 := by
    simpa only [hO7,hO8,hI10,Nat.reduceAdd,Nat.reduceDiv] using hcrop7
  have hrow7 : X 7=Q7++[10,10,8,10,4,5] := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hrow7cut
  have hrow8 : X 8=Q8++[1,1,18,0,9,10,10] := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hrow8cut
  have hrow9 : X 9=P9++[2,10,9,10,0,2] := by
    simpa only [X,hj0,Nat.reduceMul,Nat.reduceAdd,wordAt_time,cutShift,
      Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h9old
  have hne8 := prefix8_nonempty (R 8) Q8 hrow8cut
  obtain ⟨U9,_U10,_U11,_U12,_U13,_U14,_U15,x,_f,_g,_hv,_i,_z,_s,hP9,
    _hc9,hoptions,_remaining⟩ := hcor
  have hpred : ∃ U x, P9=U++[x] ∧ (x=0 ∨ x=1 ∨ x=5) := by
    refine ⟨U9,x,hP9,?_⟩
    rcases hoptions with ⟨_hjzero,hx⟩|⟨hjone,_hx⟩
    · rcases hx with h0|⟨h1,_hc⟩|h5
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h5)
    · exact False.elim ((by decide : (0:Nat)≠1) (hj0.symm.trans hjone))
  have e7 := hsteps 7 (by decide) (by decide)
  have e8 := hsteps 8 (by decide) (by decide)
  have hb7 : bounded (X 7) := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using e7.1
  have hb8 : bounded (X 8) := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using e8.1
  have hw8 := existingEightAfterCropWindow8 0 (wordAt 0 8++R 8) (wordAt 0 9++R 9) e8
  have hw8' : window (X 8) (lowInAt 0 8) 0
      [4+exitCarry (X 8) (lowInAt 0 8)] [highAAt 0 8] []=X 9++[5] := by
    simpa only [X,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using hw8
  have hTone : exitCarry T 0=1 :=
    EightBulkPhaseThreeTwoSmallCarry.phase3_two_small_prefix_carry_one
      X C (fun _ => 9) hW T Q5 Q7 Q8 P9 (third p c)
      (lowInAt 0 7) (lowInAt 0 8) (highAAt 0 8) (vPrevAt 0 7)
      ha.1 ha.2 (lowInAt_le 0 7) (lowInAt_le 0 8) hb7 hb8
      hX3 hrow5 hcarry5 hrow7 hcarry7 hcrop hrow8 hne8 hw8' hrow9 hpred
  exact ⟨Q,U1,U2,T,p,c,hPQ,hQb,hp,hPzero,hp9,hc,hX1,hc1,hX2,hX3,ha.1,ha.2,hTone⟩

theorem returning_cap_fifteen_thirteen_two_small_carry
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (hroot : R 0=P++[15,13,6,11,10,5,5,5,1,4]) :
    OpeningProfile R (word 0++P) := by
  have hfull : word 0++R 0=(word 0++P)++[15,13,6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_fifteen_thirteen_two_small_carry k R hk h (word 0++P) hfull

#print axioms returning_full_fifteen_thirteen_two_small_carry
#print axioms returning_cap_fifteen_thirteen_two_small_carry
end NeutralNineCap.EightBulkFifteenThirteenTwoSmallCarry
