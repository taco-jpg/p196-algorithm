import P196.NeutralNineCap.EightBulkTwoNinesClosing
import P196.NeutralNineCap.EightBulkTwoNinesFirstCarry
import P196.N76LiteralBridge.TerminalRightEnd

/-! Couple the genuine closing pair with the correlated opening carries
of the same two-nine returned family. The coefficient before the fixed
zero-seven entry is narrowed without a trace or a new finite table. -/
namespace NeutralNineCap.EightBulkTwoNinesPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingTwoNinesPredecessorLastCell" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.N76LiteralBridge.TerminalRightEnd
    `N76LiteralBridge.TerminalRightEnd.raw_last_cell))
macro "existingTwoNinesPredecessorFirstImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwoNinesFirstCarry
    `NeutralNineCap.EightBulkTwoNinesFirstCarry.first_image))
macro "existingTwoNinesPredecessorSecondImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwoNinesFirstCarry
    `NeutralNineCap.EightBulkTwoNinesFirstCarry.second_image))
macro "existingTwoNinesPredecessorThirdImage" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwoNinesFirstCarry
    `NeutralNineCap.EightBulkTwoNinesFirstCarry.third_image))

private theorem closing_pad_le_seven (a c : Nat)
    (ha : a=6 ∨ a=15) (hc : c≤1) : (a+c)%10≤7 := by
  rcases ha with ha|ha
  · have hm : (6+c)%10=6+c := Nat.mod_eq_of_lt (by omega)
    simpa only [ha,hm] using (show 6+c≤7 by omega)
  · have hm : (15+c)%10=5+c := by omega
    simpa only [ha,hm] using (show 5+c≤7 by omega)

private theorem closing_prefix_last_le (Q : List Nat) (a J : Nat)
    (ha : a=6 ∨ a=15) (hc : exitCarry Q 1≤1) (hJ : J≤9) :
    (window Q 1 (a/10) [(a+exitCarry Q 1)%10] [J] []).getLastD 0≤16 := by
  have hp := closing_pad_le_seven a (exitCarry Q 1) ha hc
  rcases List.eq_nil_or_concat Q with hn|⟨V,q,hQ⟩
  · subst Q
    have hh : window [] 1 (a/10) [(a+exitCarry [] 1)%10] [J] []=
        [(a+exitCarry [] 1)%10+J] := by
      simp [window,digits]
    rw [hh]
    change (a+exitCarry [] 1)%10+J≤16
    omega
  · rw [List.concat_eq_append] at hQ
    rw [hQ]
    rw [existingTwoNinesPredecessorLastCell]
    have hm : (q+a/10)%10<10 := Nat.mod_lt _ (by decide)
    have hp' : (a+exitCarry (V++[q]) 1)%10≤7 := by
      simpa only [hQ] using hp
    omega

private theorem closing_eight_image (D c : Nat) (hq : (D+c)/10=1) :
    oddTail [D,9,13,4,4,12,12,0] c 2=
      [(D+c)%10+(D+1)%10,0,7,9,9,5,5,1,4] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem closing_previous_le_fourteen (D c x : Nat)
    (hD : D≤16) (hc : c≤1) (hq : (D+c)/10=1)
    (hx : x=(D+c)%10+(D+1)%10) : x≤14 := by
  have hD9 : 9≤D := by omega
  by_cases he : D=9
  · have hc1 : c=1 := by omega
    simp only [he,hc1,Nat.reduceAdd,Nat.reduceMod] at hx
    omega
  · have hD10 : 10≤D := by omega
    have hm : (D+c)%10=D+c-10 := by omega
    have hn : (D+1)%10=D-9 := by omega
    omega

private theorem returning_closing_predecessor_bound
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (b : Nat)
    (hroot : word 0++R 0=P++[b,0,7,9,9,5,5,1,4]) : b≤14 := by
  have hs : word 0++R 0=(P++[b,0,7])++[9,9,5,5,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨Q,U,a,hX,hY,ha,hU,hQU⟩ :=
    EightBulkTwoNinesClosing.returning_full_two_nines_closing_profile
      k R hk h (P++[b,0,7]) hs
  obtain ⟨hXb,hYb,_,_he,ho⟩ := existingClosingActualWindows k R hk h
  have hQb : bounded Q := fun d hd => hXb d (by
    rw [hX]
    exact List.mem_append_left _ hd)
  have hUb : bounded U := fun d hd => hYb d (by
    rw [hY]
    exact List.mem_append_left _ hd)
  have hcQ : exitCarry Q 1≤1 := exit_bound Q 1 (by decide) hQb
  have hlast : U.getLastD 0≤16 := by
    rw [← hQU]
    exact closing_prefix_last_le Q a (highA 302) ha hcQ (by decide)
  have hUne : U≠[] := by
    intro hn
    simp only [hn,exitCarry] at hU <;> omega
  rcases List.eq_nil_or_concat U with hn|⟨V,D,hUV⟩
  · exact False.elim (hUne hn)
  · rw [List.concat_eq_append] at hUV
    have hD : D≤16 := by
      simpa only [hUV,List.getLastD_concat] using hlast
    have hVb : bounded V := fun d hd => hUb d (by
      rw [hUV]
      exact List.mem_append_left _ hd)
    let c := exitCarry V 0
    have hc : c≤1 := exit_bound V 0 (by decide) hVb
    have hq : (D+c)/10=1 := by
      have hh := hU
      rw [hUV,exit_append] at hh
      exact hh
    have hYs : word (304*k-1)++R (304*k-1)=
        V++[D,9,13,4,4,12,12,0] := by
      simpa only [hUV,List.append_assoc,List.singleton_append] using hY
    obtain ⟨W,hw⟩ := odd_window_split V [D,9,13,4,4,12,12,0] 0 2
    have hraw := hw.symm.trans (by simpa only [hYs] using ho)
    change W++oddTail [D,9,13,4,4,12,12,0] c 2=
      [9]++(word 0++R 0) at hraw
    rw [closing_eight_image D c hq,hroot] at hraw
    have hcancel :
        W++[(D+c)%10+(D+1)%10]=([9]++P)++[b] := by
      have hh : (W++[(D+c)%10+(D+1)%10])++[0,7,9,9,5,5,1,4]=
          (([9]++P)++[b])++[0,7,9,9,5,5,1,4] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using hraw
      exact List.append_cancel_right hh
    have hx : b=(D+c)%10+(D+1)%10 := by
      have hh := congrArg (fun L : List Nat => L.getLastD 0) hcancel
      simpa only [List.getLastD_concat] using hh.symm
    exact closing_previous_le_fourteen D c b hD hc hq hx

private theorem small_first_index (b c : Nat)
    (hb : b=0 ∨ b=5 ∨ b=14) (hc : c≤1) :
    (b+c)/10+b%10=0 ∨ (b+c)/10+b%10=5 := by
  rcases hb with h0|h5|h14
  · have hq : (0+c)/10=0 := Nat.div_eq_of_lt (by omega)
    exact Or.inl (by simp only [h0,hq,Nat.reduceMod,Nat.add_zero])
  · have hq : (5+c)/10=0 := Nat.div_eq_of_lt (by omega)
    exact Or.inr (by simp only [h5,hq,Nat.reduceMod,Nat.zero_add])
  · have hq : (14+c)/10=1 := by omega
    exact Or.inr (by simp only [h14,hq,Nat.reduceMod,Nat.reduceAdd])

private theorem small_third_image (s z d c1 c2 : Nat)
    (hs : s=0 ∨ s=5) (hc1 : c1≤1) (hc2 : c2≤1)
    (hz : z=(s+c1)%10+s%10)
    (hd : d=5+(z+c2)/10+(z+1)%10) : d≤8 := by
  rcases hs with hs|hs
  · have hm : (0+c1)%10=c1 := by omega
    have hz' : z=c1 := by
      simpa only [hs,hm,Nat.reduceMod,Nat.add_zero] using hz
    have hq : (z+c2)/10=0 := Nat.div_eq_of_lt (by omega)
    have hr : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    omega
  · have hm : (5+c1)%10=5+c1 := Nat.mod_eq_of_lt (by omega)
    have hz' : z=10+c1 := by
      have hh : z=(5+c1)+5 := by
        simpa only [hs,hm,Nat.reduceMod] using hz
      omega
    have hq : (z+c2)/10=1 := by omega
    have hr : (z+1)%10=1+c1 := by omega
    omega

private theorem returning_opening_small_predecessor_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (b : Nat)
    (hroot : word 0++R 0=P++[b,0,7,9,9,5,5,1,4])
    (hbad : b=0 ∨ b=5 ∨ b=14) : False := by
  have hs : word 0++R 0=(P++[b])++[0,7,9,9,5,5,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨_P1,P3,_hP1,_hcP1,hP3,hcP3⟩ :=
    EightBulkTwoNinesFirstCarry.returning_full_zero_seven_first_carry
      k R hk h (P++[b]) hs
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have h0 : X 0=P++[b,0,7,9,9,5,5,1,4] := hroot
  have hb : b≤18 := hW.source_bounded 0 (by decide) b (by rw [h0]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 :=
    existingTwoNinesEntryPrefixBound X C _ hW 0 (by decide) P _ h0
  let s := (b+c0)/10+b%10
  have hs05 : s=0 ∨ s=5 := small_first_index b c0 hbad hc0
  have hs10 : s≤10 := by omega
  obtain ⟨Q1,hw0⟩ := even_window_split P [0,7,9,9,5,5,1,4] b (C 0) 1 0 9
  have h1 : X 1=Q1++[s,7,16,18,14,10,6,5] := by
    have he := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change Q1++evenTail [b,0,7,9,9,5,5,1,4] c0 1 0=X 1++[5] at he
    rw [existingTwoNinesPredecessorFirstImage b c0 hb hc0] at he
    have hh : (Q1++[s,7,16,18,14,10,6,5])++[5]=X 1++[5] := by
      simpa only [s,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry Q1 (C 1)
  have hc1 : c1≤1 :=
    existingTwoNinesEntryPrefixBound X C _ hW 1 (by decide) Q1 _ h1
  have hf0 : (s+c1)/10=0 := Nat.div_eq_of_lt (by omega)
  let z := (s+c1)%10+s%10
  obtain ⟨Q2,hw1⟩ := odd_window_split Q1 [s,7,16,18,14,10,6,5] (C 1) 5
  have h2 : X 2=Q2++[z,15,13,18,10,1,13,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change Q2++oddTail [s,7,16,18,14,10,6,5] c1 5=X 2++[10] at he
    rw [existingTwoNinesPredecessorSecondImage s c1 hs10 hc1] at he
    have hh : (Q2++[z,15,13,18,10,1,13,10])++[10]=X 2++[10] := by
      simpa only [z,hf0,Nat.add_zero,List.append_assoc,
        List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hz18 : z≤18 := hW.source_bounded 2 (by decide) z (by rw [h2]; simp)
  let c2 := exitCarry Q2 (C 2)
  have hc2 : c2≤1 :=
    existingTwoNinesEntryPrefixBound X C _ hW 2 (by decide) Q2 _ h2
  let d := 5+(z+c2)/10+(z+1)%10
  have hd : d≤8 := small_third_image s z d c1 c2 hs05 hc1 hc2 rfl rfl
  obtain ⟨Q3,hw2⟩ := even_window_split Q2 [15,13,18,10,1,13,10] z (C 2) 1 0 9
  have h3 : X 3=Q3++[d,10,13,10,2,5,5] := by
    have he := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using hW.window2)
    change Q3++evenTail [z,15,13,18,10,1,13,10] c2 1 0=X 3++[2] at he
    have hf := existingTwoNinesPredecessorThirdImage z 0 c2 hz18 (by decide) hc2
    simp only [Nat.add_zero] at hf
    rw [hf] at he
    have hh : (Q3++[d,10,13,10,2,5,5])++[2]=X 3++[2] := by
      simpa only [d,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hprefix : P3=Q3++[d] := by
    have hh : P3++[10,13,10,2,5,5]=(Q3++[d])++[10,13,10,2,5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hP3.symm.trans h3
    exact List.append_cancel_right hh
  let c3 := exitCarry Q3 (C 3)
  have hc3 : c3≤1 :=
    existingTwoNinesEntryPrefixBound X C _ hW 3 (by decide) Q3 _ h3
  have hcarry : (d+c3)/10=1 := by
    have hh := hcP3
    rw [hprefix,exit_append] at hh
    exact hh
  omega

/-- The actual opening and closing rows of one original return eliminate
0,5,14 and every coefficient above14 immediately before its fixed
zero-seven two-nine entry. No root prefix is replaced. -/
theorem returning_full_two_nines_predecessor_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (b : Nat)
    (hroot : word 0++R 0=P++[b,0,7,9,9,5,5,1,4]) :
    1≤b ∧ b≤13 ∧ b≠5 := by
  have hb := returning_closing_predecessor_bound k R hk h P b hroot
  have hn : ¬(b=0 ∨ b=5 ∨ b=14) :=
    returning_opening_small_predecessor_impossible k R hk h P b hroot
  omega

/-- The predecessor exists inside the full row, including the bulk when
the free cap is short. The conclusion never silently extracts a free-cap
coefficient from the fixed eight-cell collar. -/
theorem returning_full_two_nines_preceded_by_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : word 0++R 0=P0++[9,9,5,5,1,4]) :
    ∃ P b, word 0++R 0=P++[b,0,7,9,9,5,5,1,4] ∧
      1≤b ∧ b≤13 ∧ b≠5 := by
  obtain ⟨Q,hQ⟩ :=
    EightBulkTwoNinesEntry.returning_full_two_nines_preceded_by_zero_seven
      k R hk h P0 hroot
  have hz : word 0++R 0=Q++[0,7,9,9,5,5,1,4] := by
    simpa only [hQ,List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hne : Q≠[] := by
    intro hn
    have hbulk : (word 0).length=8 := by rfl
    have hl := congrArg List.length hz
    simp only [hn,List.nil_append,List.length_append,hbulk,
      List.length_cons,List.length_nil] at hl
    have hlen : (R 0).length=0 := by omega
    have hRn : R 0=[] := List.length_eq_zero_iff.mp hlen
    have hh := hz
    simp only [hn,hRn,List.append_nil,List.nil_append] at hh
    have hx := congrArg (fun A : List Nat => A.getD 1 0) hh
    change 16=7 at hx
    omega
  rcases List.eq_nil_or_concat Q with hn|⟨P,b,hP⟩
  · exact False.elim (hne hn)
  · rw [List.concat_eq_append] at hP
    have hs : word 0++R 0=P++[b,0,7,9,9,5,5,1,4] := by
      simpa only [hP,List.append_assoc,List.singleton_append] using hz
    exact ⟨P,b,hs,returning_full_two_nines_predecessor_options k R hk h P b hs⟩

theorem returning_cap_two_nines_preceded_by_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (hroot : R 0=P0++[9,9,5,5,1,4]) :
    ∃ P b, word 0++R 0=P++[b,0,7,9,9,5,5,1,4] ∧
      1≤b ∧ b≤13 ∧ b≠5 := by
  apply returning_full_two_nines_preceded_by_options k R hk h (word 0++P0)
  simp only [hroot,List.append_assoc]

#print axioms returning_full_two_nines_predecessor_options
#print axioms returning_full_two_nines_preceded_by_options
#print axioms returning_cap_two_nines_preceded_by_options
end NeutralNineCap.EightBulkTwoNinesPredecessors
