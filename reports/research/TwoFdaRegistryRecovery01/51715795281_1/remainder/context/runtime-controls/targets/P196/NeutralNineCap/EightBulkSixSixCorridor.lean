import P196.NeutralNineCap.EightBulkCorridorRefinement

/-! Correlated actual phase5…14 six-six corridor. Every row retains
its full bulk collar and original physical frame. The incoming carry
and the next-row prefix exit are taken from the same actual prefixes. -/
namespace NeutralNineCap.EightBulkSixSixCorridor
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem odd_small_six_six (d c : Nat) (hd : d≤10) (hc : c≤1) :
    oddTail [d,6,6,2] c 5=
      [(d+c)%10+d%10,12+(d+c)/10,12,4,10] := by
  have hq : (d+c)/10≤1 := by omega
  have hd6 : (6+(d+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm6 : (6+(d+c)/10)%10=6+(d+c)/10 := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd6,hm6] <;> omega

private theorem even_small_six_six (y q c : Nat)
    (hy : y≤18) (hq : q≤1) (hc : c≤1) :
    evenTail [y,12+q,12,4] c 1 0=
      [2+q+(y+c)/10+(y+1)%10,6+q,7,5] := by
  have ht : (y+c)/10≤1 := by omega
  have hd : (12+q+(y+c)/10)/10=1 := by omega
  have hm : (12+q+(y+c)/10)%10=2+q+(y+c)/10 := by omega
  have hd' : (12+q+1)/10=1 := by omega
  have hm' : (12+q+1)%10=3+q := by omega
  simp [evenTail,digits,exitCarry,hd,hm,hd',hm'] <;> omega

private theorem selected_middle
    (d c e y a : Nat) (hd : 7≤d ∧ d≤10) (hc : c≤1) (he : e≤1)
    (hq : (d+c)/10=1) (hy : y=(d+c)%10+d%10)
    (ha : a=3+(y+e)/10+(y+1)%10) :
    3≤a ∧ a≤5 ∧ (a=3 → d=9 ∧ c=1 ∧ y=9 ∧ e=0) := by
  have hdopt : d=9 ∨ d=10 := by omega
  rcases hdopt with hd9|hd10
  · have hc1 : c=1 := by omega
    have hy9 : y=9 := by
      simpa only [hd9,hc1,Nat.reduceAdd,Nat.reduceMod] using hy
    have heq : (y+e)/10=e := by omega
    have hem : (y+1)%10=0 := by omega
    refine ⟨by omega,by omega,?_⟩
    intro ha3
    exact ⟨hd9,hc1,hy9,by omega⟩
  · have hmod : (d+c)%10=c := by omega
    have hmod' : d%10=0 := by omega
    have hyc : y=c := by omega
    have heq : (y+e)/10=0 := Nat.div_eq_of_lt (by omega)
    have hem : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
    refine ⟨by omega,by omega,?_⟩
    intro ha3
    omega

/-- Ten actual edges force the displayed phase5 predecessor7…10 to9,
with source-prefix exit1 and the same next-row prefix exit0. -/
theorem phase5_small_six_six_corridor
    (r : Nat) (R : Nat → List Nat) (P5 : List Nat) (d : Nat)
    (hd : 7≤d ∧ d≤10)
    (hroot : wordAt r 5++R 5=P5++[d,6,6,2])
    (hsteps : ∀ t, 5≤t → t<15 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) :
    d=9 ∧ exitCarry P5 (lowInAt r 5)=1 ∧
    ∃ P6, wordAt r 6++R 6=P6++[9,13,12,4] ∧
      exitCarry P6 (lowInAt r 6)=0 := by
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  have h7 := hsteps 7 (by decide) (by decide)
  have h8 := hsteps 8 (by decide) (by decide)
  have h9 := hsteps 9 (by decide) (by decide)
  have h10 := hsteps 10 (by decide) (by decide)
  have h11 := hsteps 11 (by decide) (by decide)
  have h12 := hsteps 12 (by decide) (by decide)
  have h13 := hsteps 13 (by decide) (by decide)
  have h14 := hsteps 14 (by decide) (by decide)
  let c := exitCarry P5 (lowInAt r 5)
  have hc : c≤1 := exit_bound P5 (lowInAt r 5) (lowInAt_le r 5) (by
    intro z hz
    apply h5.1 z
    rw [hroot]
    exact List.mem_append_left _ hz)
  let q := (d+c)/10
  let y := (d+c)%10+d%10
  have hq : q≤1 := by dsimp only [q]; omega
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [d,6,6,2] (lowInAt r 5) 5
  have hs6 : wordAt r 6++R 6=P6++[y,12+q,12,4] := by
    have he := hw5.symm.trans (by
      simpa only [hroot] using
        existingCorridorRefinementWindow5 r (wordAt r 5++R 5) (wordAt r 6++R 6) h5)
    change P6++oddTail [d,6,6,2] c 5=(wordAt r 6++R 6)++[10] at he
    rw [odd_small_six_six d c hd.2 hc] at he
    have hh : (P6++[y,12+q,12,4])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [q,y,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hy : y≤18 := h6.1 y (by rw [hs6]; simp)
  let e := exitCarry P6 (lowInAt r 6)
  have he : e≤1 := exit_bound P6 (lowInAt r 6) (lowInAt_le r 6) (by
    intro z hz
    apply h6.1 z
    rw [hs6]
    exact List.mem_append_left _ hz)
  let a := 2+q+(y+e)/10+(y+1)%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [12+q,12,4] y
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hs7 : wordAt r 7++R 7=P7++[a,6+q,7] := by
    have hh := hw6.symm.trans (by
      simpa only [hs6,Nat.zero_add] using
        existingCorridorRefinementWindow6 r (wordAt r 6++R 6) (wordAt r 7++R 7) h6)
    change P7++evenTail [y,12+q,12,4] e 1 0=(wordAt r 7++R 7)++[5] at hh
    rw [even_small_six_six y q e hy hq he] at hh
    have hh' : (P7++[a,6+q,7])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [a,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hshort7 : wordAt r 7++R 7=(P7++[a,6+q])++[7] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs7
  obtain ⟨V7,b,V8,V9,V10,hV7,hb,_,_,_,_⟩ :=
    EightBulkCorridorAdvance.first_crop_seven_extension r
      (R 7) (R 8) (R 9) (R 10) (R 11) (R 12) (R 13)
      (P7++[a,6+q]) hshort7 h7 h8 h9 h10 h11 h12
  have hbq : b=6+q := by
    have hh : (V7++[b])++[7]=((P7++[a])++[6+q])++[7] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append]
        using hV7.symm.trans hs7
    have hl := congrArg (fun L : List Nat => L.getLastD 0)
      (List.append_cancel_right hh)
    simpa only [List.getLastD_concat] using hl
  have hq1 : q=1 := by
    rcases hb with hb|hb <;> omega
  have haDef : a=3+(y+e)/10+(y+1)%10 := by
    simp only [a,hq1,Nat.reduceAdd]
  obtain ⟨ha0,ha1,hselected⟩ :=
    selected_middle d c e y a hd hc he hq1 rfl haDef
  have hs7' : wordAt r 7++R 7=P7++[a,7,7] := by
    simpa only [hq1,Nat.reduceAdd] using hs7
  let c7 := exitCarry P7 (lowInAt r 7)
  have hc7 : c7≤1 := exit_bound P7 (lowInAt r 7) (lowInAt_le r 7) (by
    intro z hz
    apply h7.1 z
    rw [hs7']
    exact List.mem_append_left _ hz)
  have ho := EightBulkOuterTail.first_crop_outer_tail r (R 7) (R 8) (R 9) h7 h8
  have hcrop := ho.2.2.2
  rw [hs7',aligned_append] at hcrop
  change (NeutralRunInverse.aligned P7 (lowInAt r 7) (a/10)++
    [(a+c7)%10+a%10,(7+(a+c7)/10)%10+7,
     (7+(7+(a+c7)/10)/10)%10+7])++[10]=
       [vPrevAt r 7]++(wordAt r 8++R 8) at hcrop
  have haDiv : a/10=0 := Nat.div_eq_of_lt (by omega)
  rw [haDiv] at hcrop
  have hda : (a+c7)/10=0 := Nat.div_eq_of_lt (by omega)
  have hma : (a+c7)%10=a+c7 := Nat.mod_eq_of_lt (by omega)
  have hma' : a%10=a := Nat.mod_eq_of_lt (by omega)
  have hadd : a+c7+a=2*a+c7 := by omega
  simp only [hda,hma,hma',hadd,Nat.add_zero,Nat.reduceDiv,Nat.reduceMod,
    Nat.reduceAdd] at hcrop
  cases hw : NeutralRunInverse.aligned P7 (lowInAt r 7) 0 with
  | nil =>
      rw [hw] at hcrop
      have hl := congrArg List.length hcrop
      simp only [List.length_append,List.length_cons,List.length_nil,wordAt_length] at hl
      omega
  | cons v P8 =>
      rw [hw] at hcrop
      have hs8 : wordAt r 8++R 8=P8++[2*a+c7,14,14,10] := by
        have hh := congrArg List.tail hcrop
        simpa only [List.cons_append,List.tail_cons,List.append_assoc,List.nil_append]
          using hh.symm
      have hshort8 : wordAt r 8++R 8=(P8++[2*a+c7])++[14,14,10] := by
        simpa only [List.append_assoc,List.singleton_append] using hs8
      obtain ⟨W8,g,W9,x,hW8,_,hopts⟩ :=
        EightBulkCorridorRefinement.phase8_double_fourteen_predecessor r
          (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15)
          (P8++[2*a+c7]) hshort8 h8 h9 h10 h11 h12 h13 h14
      have hg : g=2*a+c7 := by
        have hh : (W8++[g])++[14,14,10]=(P8++[2*a+c7])++[14,14,10] := by
          simpa only [List.append_assoc,List.singleton_append] using hW8.symm.trans hs8
        have hl := congrArg (fun L : List Nat => L.getLastD 0)
          (List.append_cancel_right hh)
        simpa only [List.getLastD_concat] using hl
      have ha3 : a=3 := by
        rcases hopts with ⟨hA,_,_⟩|⟨hA,_,_⟩|⟨hA,_,_⟩|⟨hA,_,_⟩
        · rcases hA with hA|hA <;> omega
        · rcases hA with hA|hA <;> omega
        · rcases hA with hA|hA <;> omega
        · omega
      obtain ⟨hd9,hc1,hy9,he0⟩ := hselected ha3
      refine ⟨hd9,hc1,P6,?_,he0⟩
      simpa only [hy9,hq1,Nat.reduceAdd] using hs6


#print axioms phase5_small_six_six_corridor
end NeutralNineCap.EightBulkSixSixCorridor
