import P196.NeutralNineCap.EightBulkSixSixCorridor

/-! Actual-prefix obstructions for phase5 six-six tails. The cropped row
uses the complete original frame and its exact reverse inlet. The later
zero carry is attached to the same row9 prefix by list cancellation. -/
namespace NeutralNineCap.EightBulkSixSixPrefixObstructions
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem prefix_bound (r t : Nat) (R : Nat → List Nat)
    (P S : List Nat) (hs : wordAt r t++R t=P++S)
    (he : Accept (rightFrameAtCut r t) (wordAt r t++R t)
      (wordAt r (t+1)++R (t+1))) :
    exitCarry P (lowInAt r t)≤1 :=
  exit_bound P (lowInAt r t) (lowInAt_le r t) (by
    intro z hz
    apply he.1 z
    rw [hs]
    exact List.mem_append_left _ hz)

private theorem crop7_suffix (r : Nat) (R : Nat → List Nat)
    (P S T : List Nat) (hT : T.length≤6)
    (hs : wordAt r 7++R 7=P++S)
    (him : NeutralRunInverse.aligned S (exitCarry P (lowInAt r 7)) 0=T)
    (h7 : Accept (rightFrameAtCut r 7) (wordAt r 7++R 7) (wordAt r 8++R 8))
    (h8 : Accept (rightFrameAtCut r 8) (wordAt r 8++R 8) (wordAt r 9++R 9)) :
    ∃ Q, wordAt r 8++R 8=Q++(T++[10]) := by
  have ho := EightBulkOuterTail.first_crop_outer_tail r (R 7) (R 8) (R 9) h7 h8
  have he := ho.2.2.2
  rw [hs,aligned_append,him] at he
  cases hw : NeutralRunInverse.aligned P (lowInAt r 7) (exitCarry S.reverse 0) with
  | nil =>
      rw [hw] at he
      have hl := congrArg List.length he
      simp only [List.length_append,List.length_cons,List.length_nil,
        wordAt_length] at hl
      omega
  | cons v Q =>
      rw [hw] at he
      refine ⟨Q,?_⟩
      have hh := congrArg List.tail he
      simpa only [List.cons_append,List.tail_cons,List.append_assoc,List.nil_append]
        using hh.symm

private theorem aligned_three (a c : Nat) (ha : a≤8) (hc : c≤1) :
    NeutralRunInverse.aligned [a,7,7] c 0=[2*a+c,14,14] := by
  have hd : (a+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (a+c)%10=a+c := Nat.mod_eq_of_lt (by omega)
  have hm0 : a%10=a := Nat.mod_eq_of_lt (by omega)
  simp [NeutralRunInverse.aligned,digits,exitCarry,hd,hm,hm0] <;> omega

private theorem aligned_four (a b c : Nat)
    (ha : a≤18) (hb : b≤7) (hc : c≤1) :
    NeutralRunInverse.aligned [a,b,7,7] c 0=
      [(a+c)%10+a%10,2*b+(a+c)/10,14,14] := by
  have hq : (a+c)/10≤1 := by omega
  have hbd : b/10=0 := Nat.div_eq_of_lt (by omega)
  have hbm : b%10=b := Nat.mod_eq_of_lt (by omega)
  have hbqd : (b+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hbqm : (b+(a+c)/10)%10=b+(a+c)/10 :=
    Nat.mod_eq_of_lt (by omega)
  simp [NeutralRunInverse.aligned,digits,exitCarry,hbd,hbm,hbqd,hbqm] <;> omega

private theorem even8_long (F g c : Nat)
    (hF : F≤18) (hg : g=6 ∨ g=7 ∨ g=14) (hc : c≤1) :
    evenTail [F,g,14,14,10] c 0 4=
      [(g+(F+c)/10)%10+(F+g/10)%10,
       4+(g+(F+c)/10)/10+(g+1)%10,10,6,5] := by
  have hq : (F+c)/10≤1 := by omega
  rcases hg with rfl|rfl|rfl
  · have hd : (6+(F+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (6+(F+c)/10)%10=6+(F+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp [evenTail,digits,exitCarry,hd,hm] <;> omega
  · have hd : (7+(F+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : (7+(F+c)/10)%10=7+(F+c)/10 :=
      Nat.mod_eq_of_lt (by omega)
    simp [evenTail,digits,exitCarry,hd,hm] <;> omega
  · have hd : (14+(F+c)/10)/10=1 := by omega
    have hm : (14+(F+c)/10)%10=4+(F+c)/10 := by omega
    simp [evenTail,digits,exitCarry,hd,hm] <;> omega

private theorem phase8_long_reset (r : Nat) (R : Nat → List Nat)
    (P8 : List Nat) (F g : Nat) (hg : g=6 ∨ g=7 ∨ g=14)
    (hs8 : wordAt r 8++R 8=P8++[F,g,14,14,10])
    (hsteps : ∀ t, 5≤t → t<15 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) :
    ∃ P9, exitCarry
      (P9++[(g+(F+exitCarry P8 (lowInAt r 8))/10)%10+(F+g/10)%10])
      (lowInAt r 9)=0 := by
  have h8 := hsteps 8 (by decide) (by decide)
  have hshort8 : wordAt r 8++R 8=(P8++[F,g])++[14,14,10] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hs8
  obtain ⟨W8,a,W9,x,hW8,hW9,hopts⟩ :=
    EightBulkCorridorRefinement.phase8_double_fourteen_predecessor r
      (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15)
      (P8++[F,g]) hshort8 h8
      (hsteps 9 (by decide) (by decide))
      (hsteps 10 (by decide) (by decide))
      (hsteps 11 (by decide) (by decide))
      (hsteps 12 (by decide) (by decide))
      (hsteps 13 (by decide) (by decide))
      (hsteps 14 (by decide) (by decide))
  have hag : a=g := by
    have he : (W8++[a])++[14,14,10]=((P8++[F])++[g])++[14,14,10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append]
        using hW8.symm.trans hs8
    have hh := congrArg (fun L : List Nat => L.getLastD 0)
      (List.append_cancel_right he)
    simpa only [List.getLastD_concat] using hh
  have hreset : exitCarry W9 (lowInAt r 9)=0 := by
    rcases hopts with ⟨_,_,hz⟩|⟨_,_,hz⟩|⟨_,_,hz⟩|⟨ha,_,_⟩
    · exact hz
    · exact hz
    · exact hz
    · rcases hg with hg|hg|hg <;> omega
  have hF : F≤18 := h8.1 F (by rw [hs8]; simp)
  let c := exitCarry P8 (lowInAt r 8)
  have hc : c≤1 := prefix_bound r 8 R P8 _ hs8 h8
  let G := (g+(F+c)/10)%10+(F+g/10)%10
  let H := 4+(g+(F+c)/10)/10+(g+1)%10
  obtain ⟨P9,hw8⟩ := even_window_split P8 [g,14,14,10] F
    (lowInAt r 8) 0 4 (highAAt r 8)
  have hs9 : wordAt r 9++R 9=P9++[G,H,10,6] := by
    have he := hw8.symm.trans (by
      simpa only [hs8] using
        existingCorridorAdvanceWindow8 r (wordAt r 8++R 8) (wordAt r 9++R 9) h8)
    change P9++evenTail [F,g,14,14,10] c 0 4=(wordAt r 9++R 9)++[5] at he
    rw [even8_long F g c hF hg hc] at he
    have hh : (P9++[G,H,10,6])++[5]=(wordAt r 9++R 9)++[5] := by
      simpa only [G,H,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hHx : H=x := by
    have he : ((P9++[G])++[H])++[10,6]=(W9++[x])++[10,6] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append]
        using hs9.symm.trans hW9
    have hh := congrArg (fun L : List Nat => L.getLastD 0)
      (List.append_cancel_right he)
    simpa only [List.getLastD_concat] using hh
  have hWP : W9=P9++[G] := by
    have he : W9++[x,10,6]=(P9++[G])++[x,10,6] := by
      simpa only [hHx,List.append_assoc,List.cons_append,List.nil_append]
        using hW9.symm.trans hs9
    exact List.append_cancel_right he
  refine ⟨P9,?_⟩
  change exitCarry (P9++[G]) (lowInAt r 9)=0
  rw [←hWP]
  exact hreset

private theorem odd5_eleven (c : Nat) (hc : c≤1) :
    oddTail [11,6,6,2] c 5=[2+c,13,12,4,10] := by
  have hd : (11+c)/10=1 := by omega
  have hm : (11+c)%10=1+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm] <;> omega

private theorem even6_eleven (c e : Nat) (hc : c≤1) (he : e≤1) :
    evenTail [2+c,13,12,4] e 1 0=[6+c,7,7,5] := by
  have hd : (2+c+e)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (2+c+1)%10=3+c := by omega
  simp [evenTail,digits,exitCarry,hd,hm] <;> omega

private theorem phase5_eleven_carry (r : Nat) (R : Nat → List Nat)
    (P5 : List Nat) (hs5 : wordAt r 5++R 5=P5++[11,6,6,2])
    (hsteps : ∀ t, 5≤t → t<15 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) :
    exitCarry P5 (lowInAt r 5)=1 := by
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  have h7 := hsteps 7 (by decide) (by decide)
  have h8 := hsteps 8 (by decide) (by decide)
  let c := exitCarry P5 (lowInAt r 5)
  have hc : c≤1 := prefix_bound r 5 R P5 _ hs5 h5
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [11,6,6,2] (lowInAt r 5) 5
  have hs6 : wordAt r 6++R 6=P6++[2+c,13,12,4] := by
    have he := hw5.symm.trans (by simpa only [hs5] using
      existingCorridorRefinementWindow5 r (wordAt r 5++R 5) (wordAt r 6++R 6) h5)
    change P6++oddTail [11,6,6,2] c 5=(wordAt r 6++R 6)++[10] at he
    rw [odd5_eleven c hc] at he
    have hh : (P6++[2+c,13,12,4])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let e := exitCarry P6 (lowInAt r 6)
  have he : e≤1 := prefix_bound r 6 R P6 _ hs6 h6
  obtain ⟨P7,hw6⟩ := even_window_split P6 [13,12,4] (2+c)
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hs7 : wordAt r 7++R 7=P7++[6+c,7,7] := by
    have hh := hw6.symm.trans (by simpa only [hs6,Nat.zero_add] using
      existingCorridorRefinementWindow6 r (wordAt r 6++R 6) (wordAt r 7++R 7) h6)
    change P7++evenTail [2+c,13,12,4] e 1 0=(wordAt r 7++R 7)++[5] at hh
    rw [even6_eleven c e hc he] at hh
    have hh' : (P7++[6+c,7,7])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c7 := exitCarry P7 (lowInAt r 7)
  have hc7 : c7≤1 := prefix_bound r 7 R P7 _ hs7 h7
  obtain ⟨P8,hs8⟩ := crop7_suffix r R P7 [6+c,7,7]
    [2*(6+c)+c7,14,14] (by simp only [List.length_cons, List.length_nil]; decide) hs7
    (aligned_three (6+c) c7 (by omega) hc7) h7 h8
  have hs8' : wordAt r 8++R 8=P8++[2*(6+c)+c7,14,14,10] := by
    simpa only [List.cons_append,List.nil_append] using hs8
  have hshort : wordAt r 8++R 8=(P8++[2*(6+c)+c7])++[14,14,10] := by
    simpa only [List.append_assoc,List.singleton_append] using hs8'
  obtain ⟨W8,g,W9,x,hW8,_,hopts⟩ :=
    EightBulkCorridorRefinement.phase8_double_fourteen_predecessor r
      (R 8) (R 9) (R 10) (R 11) (R 12) (R 13) (R 14) (R 15)
      (P8++[2*(6+c)+c7]) hshort h8
      (hsteps 9 (by decide) (by decide))
      (hsteps 10 (by decide) (by decide))
      (hsteps 11 (by decide) (by decide))
      (hsteps 12 (by decide) (by decide))
      (hsteps 13 (by decide) (by decide))
      (hsteps 14 (by decide) (by decide))
  have hg : g=2*(6+c)+c7 := by
    have he : (W8++[g])++[14,14,10]=(P8++[2*(6+c)+c7])++[14,14,10] := by
      simpa only [List.append_assoc,List.singleton_append] using hW8.symm.trans hs8'
    have hh := congrArg (fun L : List Nat => L.getLastD 0)
      (List.append_cancel_right he)
    simpa only [List.getLastD_concat] using hh
  change c=1
  rcases hopts with ⟨hA,_,_⟩|⟨hA,_,_⟩|⟨hA,_,_⟩|⟨hA,_,_⟩
  · rcases hA with hA|hA <;> omega
  · rcases hA with hA|hA <;> omega
  · rcases hA with hA|hA <;> omega
  · omega

private theorem even6_zero_three (c : Nat) (hc : c≤1) :
    evenTail [0,3,13,12,4] c 1 0=[3,7,7,7,5] := by
  have hcopt : c=0 ∨ c=1 := by omega
  rcases hcopt with rfl|rfl <;> decide

/-- A small coefficient before the phase5 eleven tail is impossible.
The obstruction uses actual edges5 through14 and their original prefixes. -/
theorem phase5_eleven_small_prefix_impossible
    (r : Nat) (R : Nat → List Nat) (P5 : List Nat) (j : Nat)
    (hj : j≤9) (hs5 : wordAt r 5++R 5=P5++[j,11,6,6,2])
    (hsteps : ∀ t, 5≤t → t<15 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) : False := by
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  have h7 := hsteps 7 (by decide) (by decide)
  have h8 := hsteps 8 (by decide) (by decide)
  have hshort : wordAt r 5++R 5=(P5++[j])++[11,6,6,2] := by
    simpa only [List.append_assoc,List.singleton_append] using hs5
  have hcshort := phase5_eleven_carry r R (P5++[j]) hshort hsteps
  let c5 := exitCarry P5 (lowInAt r 5)
  have hc5 : c5≤1 := prefix_bound r 5 R P5 _ hs5 h5
  have hq : (j+c5)/10=1 := by
    rw [exit_append] at hcshort
    change (j+c5)/10=1 at hcshort
    exact hcshort
  have hj9 : j=9 := by omega
  have hc51 : c5=1 := by omega
  have hs5' : wordAt r 5++R 5=P5++[9,11,6,6,2] := by
    simpa only [hj9] using hs5
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [9,11,6,6,2] (lowInAt r 5) 5
  have hs6 : wordAt r 6++R 6=P6++[0,3,13,12,4] := by
    have he := hw5.symm.trans (by simpa only [hs5'] using
      existingCorridorRefinementWindow5 r (wordAt r 5++R 5) (wordAt r 6++R 6) h5)
    change P6++oddTail [9,11,6,6,2] c5 5=(wordAt r 6++R 6)++[10] at he
    have him : oddTail [9,11,6,6,2] 1 5=[0,3,13,12,4,10] := by decide
    rw [hc51,him] at he
    have hh : (P6++[0,3,13,12,4])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c6 := exitCarry P6 (lowInAt r 6)
  have hc6 : c6≤1 := prefix_bound r 6 R P6 _ hs6 h6
  obtain ⟨P7,hw6⟩ := even_window_split P6 [3,13,12,4] 0
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hs7 : wordAt r 7++R 7=P7++[3,7,7,7] := by
    have he := hw6.symm.trans (by simpa only [hs6,Nat.zero_add] using
      existingCorridorRefinementWindow6 r (wordAt r 6++R 6) (wordAt r 7++R 7) h6)
    change P7++evenTail [0,3,13,12,4] c6 1 0=(wordAt r 7++R 7)++[5] at he
    rw [even6_zero_three c6 hc6] at he
    have hh : (P7++[3,7,7,7])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c7 := exitCarry P7 (lowInAt r 7)
  have hc7 : c7≤1 := prefix_bound r 7 R P7 _ hs7 h7
  have him : NeutralRunInverse.aligned [3,7,7,7] c7 0=[6+c7,14,14,14] := by
    have hh := aligned_four 3 7 c7 (by decide) (by decide) hc7
    have hF : (3+c7)%10+3%10=6+c7 := by omega
    have hq7 : (3+c7)/10=0 := by omega
    simpa only [hF,hq7,Nat.reduceMul,Nat.add_zero] using hh
  obtain ⟨P8,hs8⟩ := crop7_suffix r R P7 [3,7,7,7]
    [6+c7,14,14,14] (by simp only [List.length_cons, List.length_nil]; decide) hs7 him h7 h8
  have hs8' : wordAt r 8++R 8=P8++[6+c7,14,14,14,10] := by
    simpa only [List.cons_append,List.nil_append] using hs8
  let c8 := exitCarry P8 (lowInAt r 8)
  have hc8 : c8≤1 := prefix_bound r 8 R P8 _ hs8' h8
  obtain ⟨P9,hreset⟩ := phase8_long_reset r R P8 (6+c7) 14
    (Or.inr (Or.inr rfl)) hs8' hsteps
  have hG : (14+(6+c7+c8)/10)%10+(6+c7+14/10)%10=11+c7 := by omega
  change exitCarry (P9++[(14+(6+c7+c8)/10)%10+(6+c7+14/10)%10])
    (lowInAt r 9)=0 at hreset
  rw [hG,exit_append] at hreset
  change (11+c7+exitCarry P9 (lowInAt r 9))/10=0 at hreset
  omega

private theorem odd5_nine_long (j c : Nat) (hq : (j+c)/10=1) :
    oddTail [j,9,6,6,2] c 5=
      [(j+c)%10+j%10,9,13,12,4,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem even6_nine_long (C c : Nat) (hq : (C+c)/10=0) :
    evenTail [C,9,13,12,4] c 1 0=[9+(C+1)%10,3,7,7,5] := by
  simp [evenTail,digits,exitCarry,hq]

private theorem nine_next_lower (C c7 c8 E F g : Nat)
    (hC : 6≤C ∧ C≤9) (hc7 : c7≤1) (hc8 : c8≤1)
    (hE : E=9+(C+1)%10)
    (hF : F=(E+c7)%10+E%10)
    (hg : g=6+(E+c7)/10) :
    10≤(g+(F+c8)/10)%10+(F+g/10)%10 := by
  have hEopt : E=9 ∨ (16≤E ∧ E≤18) := by omega
  rcases hEopt with hE9|hEhi
  · have hc7opt : c7=0 ∨ c7=1 := by omega
    rcases hc7opt with hc70|hc71 <;> omega
  · have hEq : (E+c7)/10=1 := by omega
    have hFb : 12≤F ∧ F≤17 := by omega
    have hg7 : g=7 := by omega
    have hFq : (F+c8)/10=1 := by omega
    have hm1 : (g+(F+c8)/10)%10=8 := by omega
    have hm2 : (F+g/10)%10=F-10 := by omega
    omega

/-- The phase5 nine tail cannot have predecessor9 or a predecessor at
least13. The phase6 reset and the phase9 reset use the same actual rows. -/
theorem phase5_nine_large_prefix_impossible
    (r : Nat) (R : Nat → List Nat) (P5 : List Nat) (j : Nat)
    (hj : j=9 ∨ 13≤j)
    (hs5 : wordAt r 5++R 5=P5++[j,9,6,6,2])
    (hsteps : ∀ t, 5≤t → t<15 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t)
        (wordAt r (t+1)++R (t+1))) : False := by
  have h5 := hsteps 5 (by decide) (by decide)
  have h6 := hsteps 6 (by decide) (by decide)
  have h7 := hsteps 7 (by decide) (by decide)
  have h8 := hsteps 8 (by decide) (by decide)
  have hshort : wordAt r 5++R 5=(P5++[j])++[9,6,6,2] := by
    simpa only [List.append_assoc,List.singleton_append] using hs5
  obtain ⟨_,hcshort,Q6,hQ6,hQ60⟩ :=
    EightBulkSixSixCorridor.phase5_small_six_six_corridor r R (P5++[j]) 9
      ⟨by decide,by decide⟩ hshort hsteps
  let c5 := exitCarry P5 (lowInAt r 5)
  have hc5 : c5≤1 := prefix_bound r 5 R P5 _ hs5 h5
  have hj18 : j≤18 := h5.1 j (by rw [hs5]; simp)
  have hq5 : (j+c5)/10=1 := by
    rw [exit_append] at hcshort
    change (j+c5)/10=1 at hcshort
    exact hcshort
  let C := (j+c5)%10+j%10
  obtain ⟨P6,hw5⟩ := odd_window_split P5 [j,9,6,6,2] (lowInAt r 5) 5
  have hs6 : wordAt r 6++R 6=P6++[C,9,13,12,4] := by
    have he := hw5.symm.trans (by simpa only [hs5] using
      existingCorridorRefinementWindow5 r (wordAt r 5++R 5) (wordAt r 6++R 6) h5)
    change P6++oddTail [j,9,6,6,2] c5 5=(wordAt r 6++R 6)++[10] at he
    rw [odd5_nine_long j c5 hq5] at he
    have hh : (P6++[C,9,13,12,4])++[10]=(wordAt r 6++R 6)++[10] := by
      simpa only [C,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hQP : Q6=P6++[C] := by
    have he : Q6++[9,13,12,4]=(P6++[C])++[9,13,12,4] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ6.symm.trans hs6
    exact List.append_cancel_right he
  let c6 := exitCarry P6 (lowInAt r 6)
  have hq6 : (C+c6)/10=0 := by
    rw [hQP,exit_append] at hQ60
    change (C+c6)/10=0 at hQ60
    exact hQ60
  have hC9 : C≤9 := by omega
  have hC6 : 6≤C := by
    dsimp only [C]
    rcases hj with hj9|hj13 <;> omega
  let E := 9+(C+1)%10
  obtain ⟨P7,hw6⟩ := even_window_split P6 [9,13,12,4] C
    (lowInAt r 6) 1 0 (highAAt r 6)
  have hs7 : wordAt r 7++R 7=P7++[E,3,7,7] := by
    have he := hw6.symm.trans (by simpa only [hs6,Nat.zero_add] using
      existingCorridorRefinementWindow6 r (wordAt r 6++R 6) (wordAt r 7++R 7) h6)
    change P7++evenTail [C,9,13,12,4] c6 1 0=(wordAt r 7++R 7)++[5] at he
    rw [even6_nine_long C c6 hq6] at he
    have hh : (P7++[E,3,7,7])++[5]=(wordAt r 7++R 7)++[5] := by
      simpa only [E,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hE : E≤18 := h7.1 E (by rw [hs7]; simp)
  let c7 := exitCarry P7 (lowInAt r 7)
  have hc7 : c7≤1 := prefix_bound r 7 R P7 _ hs7 h7
  let F := (E+c7)%10+E%10
  let g := 6+(E+c7)/10
  have him : NeutralRunInverse.aligned [E,3,7,7] c7 0=[F,g,14,14] := by
    simpa only [F,g,Nat.reduceMul] using
      aligned_four E 3 c7 hE (by decide) hc7
  obtain ⟨P8,hs8⟩ := crop7_suffix r R P7 [E,3,7,7]
    [F,g,14,14] (by simp only [List.length_cons, List.length_nil]; decide) hs7 him h7 h8
  have hs8' : wordAt r 8++R 8=P8++[F,g,14,14,10] := by
    simpa only [List.cons_append,List.nil_append] using hs8
  have hg : g=6 ∨ g=7 ∨ g=14 := by
    dsimp only [g]
    omega
  let c8 := exitCarry P8 (lowInAt r 8)
  have hc8 : c8≤1 := prefix_bound r 8 R P8 _ hs8' h8
  obtain ⟨P9,hreset⟩ := phase8_long_reset r R P8 F g hg hs8' hsteps
  have hG := nine_next_lower C c7 c8 E F g ⟨hC6,hC9⟩ hc7 hc8 rfl rfl rfl
  change exitCarry (P9++[(g+(F+c8)/10)%10+(F+g/10)%10])
    (lowInAt r 9)=0 at hreset
  rw [exit_append] at hreset
  change ((g+(F+c8)/10)%10+(F+g/10)%10+exitCarry P9 (lowInAt r 9))/10=0 at hreset
  omega

#print axioms phase5_eleven_small_prefix_impossible
#print axioms phase5_nine_large_prefix_impossible
end NeutralNineCap.EightBulkSixSixPrefixObstructions
