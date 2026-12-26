import P196.NeutralNineCap.EightBulkPhaseThreeSeventeenEighteenCarryOne
import P196.NeutralNineCap.EightBulkThirteenFourteenNinePredecessors
import P196.NeutralNineCap.EightBulkEvenClosingPredecessor

/-! The genuine nine predecessor forces the same crop7 prefix carry one.
The correlated late-eight alternatives then retain only the F18 branch,
with its actual phase15,17,19 and21 carries preserved. -/
namespace NeutralNineCap.EightBulkThirteenFourteenNineCarryOne
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem bit (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by omega

private theorem padded_window_append (S : List Nat) (t h low J : Nat) :
    window (S++[t]) 1 h [low] [J] [] =
      window S 1 ((t+h)/10) [(t+exitCarry S 1)%10] [J] []++
        [low+(t+h)%10] := by
  have hlo : digits (S++[t]) 1=digits S 1++[(t+exitCarry S 1)%10] := by
    simp [digits_append,digits]
  have hhi : (digits (S++[t]).reverse h).reverse=
      (digits S.reverse ((t+h)/10)).reverse++[(t+h)%10] := by
    simp [List.reverse_append,digits_append,digits,exitCarry]
  unfold window
  rw [hlo,hhi]
  simp only [List.append_nil]
  have hz := List.zipWith_append (f := fun x y : Nat => x+y)
    (l₁ := digits S 1++[(t+exitCarry S 1)%10])
    (l₂ := [J]++(digits S.reverse ((t+h)/10)).reverse)
    (l₁' := [low]) (l₂' := [(t+h)%10]) (by simp [digits_length])
  simpa only [List.append_assoc,List.cons_append,List.nil_append,
    List.zipWith_cons_cons,List.zipWith_nil_left] using hz

private theorem aligned_last_one (U : List Nat) (a : Nat) :
    aligned (U++[a]) 0 1=
      aligned U 0 ((a+1)/10)++[(a+exitCarry U 0)%10+(a+1)%10] := by
  rw [aligned_append]
  simp [NeutralRunInverse.aligned,digits,exitCarry]

private theorem four_pair_zero (e g : Nat)
    (hfirst : (4+e)/10=0)
    (hsecond : ((4+e)%10+5+g)/10=0) : e=0 ∧ g=0 := by
  have hs : 4+e<10 := by omega
  rw [Nat.mod_eq_of_lt hs] at hsecond
  omega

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

private theorem nine_opening_suffix
    (T W Y N : List Nat) (hcT : exitCarry T 1≤1) (hWb : bounded W)
    (hWindow : W=window (T++[9]) 1 1 [3+exitCarry (T++[9]) 1] [9] [])
    (hWzero : exitCarry W 0=0)
    (hAligned : Y=aligned W 0 1) (hYzero : exitCarry Y 1=0)
    (hNwindow : N=window Y 1 0 [9] [9] []) :
    ∃ M : List Nat, N=M++[17+exitCarry T 1] := by
  rcases bit (exitCarry T 1) hcT with hd0|hd1
  · let U := window T 1 1 [9] [9] []
    have hWsplit : W=U++[3] := by
      rw [hWindow,padded_window_append]
      simp only [exit_append,exitCarry,hd0,Nat.add_zero,Nat.reduceAdd,
        Nat.reduceDiv,Nat.reduceMod,U]
    have hUb : bounded U := fun a ha => hWb a (by
      rw [hWsplit]
      exact List.mem_append_left [3] ha)
    have hcU : exitCarry U 0≤1 := exit_bound U 0 (by decide) hUb
    have hUone : exitCarry U 0=1 := by
      rcases bit (exitCarry U 0) hcU with h0|h1
      · exact False.elim
          (EightBulkEvenClosingPredecessor.zero_prefix_nine_window_impossible T 9 hd0 h0)
      · exact h1
    let L := aligned U 0 0
    have hYsplit : Y=L++[8] := by
      rw [hAligned,hWsplit,aligned_last_one]
      simp only [hUone,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,L]
    let M := window L 1 0 [(8+exitCarry L 1)%10] [9] []
    have hNsplit : N=M++[17] := by
      rw [hNwindow,hYsplit,padded_window_append]
      simp only [Nat.add_zero,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd,M]
    exact ⟨M,by simpa only [hd0,Nat.add_zero] using hNsplit⟩
  · let U := window T 1 1 [0] [9] []
    have hWsplit : W=U++[4] := by
      rw [hWindow,padded_window_append]
      simp only [exit_append,exitCarry,hd1,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,U]
    let L := aligned U 0 0
    let y := (4+exitCarry U 0)%10+5
    have hYsplit : Y=L++[y] := by
      rw [hAligned,hWsplit,aligned_last_one]
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,L,y]
    have hfirst : (4+exitCarry U 0)/10=0 := by
      simpa only [hWsplit,exit_append,exitCarry] using hWzero
    have hsecond : ((4+exitCarry U 0)%10+5+exitCarry L 1)/10=0 := by
      simpa only [hYsplit,exit_append,exitCarry,y] using hYzero
    have hz := four_pair_zero (exitCarry U 0) (exitCarry L 1) hfirst hsecond
    have hy : y=9 := by
      simp only [y,hz.1,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd]
    let M := window L 1 0 [9] [9] []
    have hNsplit : N=M++[18] := by
      rw [hNwindow,hYsplit,hy,padded_window_append]
      simp only [hz.2,Nat.add_zero,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,M]
    exact ⟨M,by simpa only [hd1,Nat.reduceAdd] using hNsplit⟩

private theorem one_middle (c d : Nat) (hc : c≤1) (hd : d≤1) :
    10≤2*(5+c)+d ∧ 2*(5+c)+d≤13 := by omega

private theorem middle_six_nine (H c : Nat) (hlo : 10≤H) (hhi : H≤13) (hc : c≤1) :
    6≤4+(H+c)/10+(H+1)%10 ∧ 4+(H+c)/10+(H+1)%10≤9 := by
  have hq : (H+c)/10=1 := by omega
  have hm : (H+1)%10=H-9 := by omega
  rw [hq,hm]
  omega

private theorem extra_zero (q : Nat) (h : 8=8+q) : q=0 := by omega

private theorem zero_quotient_range (I c : Nat) (hlo : 6≤I)
    (hq : (I+c)/10=0) :
    12≤(I+c)%10+I%10 ∧ (I+c)%10+I%10≤18 := by
  have hs : I+c<10 := by omega
  have hi : I<10 := by omega
  rw [Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hi]
  omega

private theorem next_large (Z c : Nat) (hlo : 12≤Z) (hhi : Z≤18) :
    10≤6+(Z+c)/10+(Z+1)%10 := by
  have hm : (Z+1)%10=Z-9 := by omega
  rw [hm]
  omega

private theorem large_prefix_one (a c : Nat) (ha : 10≤a) (hc : (a+c)/10≤1) :
    (a+c)/10=1 := by omega

private theorem phase9_six_late_eight_carry_one
    (r : Nat) (R : Nat → List Nat) (N Q15 : List Nat)
    (hsteps : ∀ t, 9≤t → t<15 →
      Accept (rightFrameAtCut r t) (wordAt r t++R t) (wordAt r (t+1)++R (t+1)))
    (hrow9 : wordAt r 9++R 9=N++[6,1,2,10,9,10,0,2])
    (hrow15 : wordAt r 15++R 15=Q15++[8,9,11,4])
    (hcQ : exitCarry Q15 (lowInAt r 15)≤1) :
    exitCarry Q15 (lowInAt r 15)=1 := by
  let X : Nat → List Nat := fun t => wordAt r t++R t
  obtain ⟨_P10,_P11,_P12,_P13,_P14,V15,_F,G,H,I,Z,q,A,c9,c11,c12,c13,c14,
    _hc9,_hc11,_hc12,_hc13,_hc14,hcb9,hcb11,hcb12,_hcb13,_hcb14,
    _hF,hG,hH,hI,hZ,hq,hA,_hIoptions,_h10,_h11,_h12,_h13,_h14,h15⟩ :=
    EightBulkPhaseNineFiveSixOneProfile.phase9_five_six_one_profile
      r X N 1 (by decide) hsteps hrow9
  have hpair : Q15++[8]=(V15++[A])++[8+q] := by
    have hh : (Q15++[8])++[9,11,4]=((V15++[A])++[8+q])++[9,11,4] := by
      simpa only [X,List.append_assoc,List.cons_append,List.nil_append] using hrow15.symm.trans h15
    exact List.append_cancel_right hh
  have hq0 : q=0 := extra_zero q (last_cell_eq Q15 (V15++[A]) 8 (8+q) hpair)
  have hQ15 : Q15=V15++[A] := by
    have hh : Q15++[8]=(V15++[A])++[8] := by
      simpa only [hq0,Nat.add_zero] using hpair
    exact List.append_cancel_right hh
  have hG5 : G=5+c9 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using hG
  have hHrange : 10≤H ∧ H≤13 := by
    rw [hH,hG5]
    exact one_middle c9 c11 hcb9 hcb11
  have hIrange : 6≤I ∧ I≤9 := by
    rw [hI]
    exact middle_six_nine H c12 hHrange.1 hHrange.2 hcb12
  have hZrange : 12≤Z ∧ Z≤18 := by
    rw [hZ]
    exact zero_quotient_range I c13 hIrange.1 (hq.symm.trans hq0)
  have hAlarge : 10≤A := by
    rw [hA,hq0,Nat.add_zero]
    exact next_large Z c14 hZrange.1 hZrange.2
  have hc : (A+exitCarry V15 (lowInAt r 15))/10≤1 := by
    simpa only [hQ15,exit_append,exitCarry] using hcQ
  simpa only [hQ15,exit_append,exitCarry] using
    large_prefix_one A (exitCarry V15 (lowInAt r 15)) hAlarge hc

private theorem one_case (v w a c : Nat)
    (h : EightBulkPhaseFifteenEightCarryProfile.CarryCases 1 v w a c) :
    v=1 ∧ w=1 ∧ a=2 ∧ c=0 := by
  rcases h with h|h|h
  · exact False.elim ((by decide : (1:Nat)≠0) h.1)
  · exact False.elim ((by decide : (1:Nat)≠0) h.1)
  · exact ⟨h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

def RootProfile (R : Nat → List Nat) (Q : List Nat) : Prop :=
  EightBulkThirteenFourteenNinePredecessors.RootProfile R Q ∧
    ∃ P7 P8 V9 Q15 P16 P17 P18 P19 P20 P21 : List Nat,
      word 7++R 7=P7++[12,9,14,10,8,10,4,5] ∧
      exitCarry P7 (lowInAt 0 7)=1 ∧ aligned P7 (lowInAt 0 7) 1=[0]++P8 ∧
      word 9++R 9=V9++[6,1,2,10,9,10,0,2] ∧
      wordAt 0 15++R 15=Q15++[8,9,11,4] ∧ exitCarry Q15 (lowInAt 0 15)=1 ∧
      EightBulkPhaseFifteenEightCarryProfile.Profile 0 R Q15 P21 2 ∧
      aligned Q15 (lowInAt 0 15) 0=[vPrevAt 0 15]++P16 ∧
      wordAt 0 16++R 16=P16++[18,9,2,9,10] ∧
      wordAt 0 17++R 17=P17++[8,12,12,0] ∧ exitCarry P17 (lowInAt 0 17)=1 ∧
      wordAt 0 18++R 18=P18++[18,5,5,1] ∧
      wordAt 0 19++R 19=P19++[14,10,6] ∧ exitCarry P19 (lowInAt 0 19)=1 ∧
      wordAt 0 20++R 20=P20++[10,1,13] ∧
      wordAt 0 21++R 21=P21++[2,5] ∧ exitCarry P21 (lowInAt 0 21)=0

theorem returning_full_fourteen_fourteen_nine_carry_one
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (P : List Nat)
    (hroot : word 0++R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window P 1 1 [(14+exitCarry P 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, P=Q++[13] ∧ RootProfile R Q := by
  obtain ⟨Q,hP,hprior⟩ :=
    EightBulkThirteenFourteenNinePredecessors.returning_full_fourteen_fourteen_nine_predecessor
      k R hk h P hroot hzero
  have hbase : EightBulkThirteenFourteenEightCarryProfile.RootProfile R Q := hprior.1
  have hcorrelated : EightBulkThirteenFourteenZeroLateProfile.CorrelatedProfile R Q := hbase.1.1
  obtain ⟨T,hQsplit⟩ := hprior.2
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hOpen : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hfullQ : word 0++R 0=Q++[13,14,14,13,6,11,10,5,5,5,1,4] := by
    simpa only [hP,List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hQb : bounded Q := fun a ha => hOpen.source_bounded 0 (by decide) a (by
    rw [hfullQ]
    exact List.mem_append_left _ ha)
  have hTb : bounded T := fun a ha => hQb a (by rw [hQsplit]; exact List.mem_append_left [9] ha)
  have hcT : exitCarry T 1≤1 := exit_bound T 1 (by decide) hTb
  obtain ⟨W,Y,N,_Q7,hWindow,hWzero,hAligned,hYzero,hNwindow,_hNcarry,
    hrow1,_hrow2,hrow3,_hrow7,_hcarry7⟩ := hcorrelated.1
  have hWb : bounded W := fun a ha => hOpen.source_bounded 1 (by decide) a (by
    rw [hrow1]
    exact List.mem_append_left _ ha)
  have hWindow9 : W=window (T++[9]) 1 1 [3+exitCarry (T++[9]) 1] [9] [] := by
    simpa only [hQsplit] using hWindow
  obtain ⟨M,hNsplit⟩ := nine_opening_suffix T W Y N hcT hWb hWindow9
    hWzero hAligned hYzero hNwindow
  obtain ⟨_N0,_Q70,_Q8,_P9,_P15,_P70,_P80,_V90,_c0,
    _h30,_hc30,_h70,_hc70,_h80,_h90,_hc90,_hcrop,hprefix,
    _h150,_hc150,_hlate,_h9late,_hc0,_hcb0,_hQ70,_hQ80,_hcrop0,_hP90,_hcb90,_hcases⟩ :=
    hcorrelated.2
  obtain ⟨P5,_P6,P7,P8,V9,c,hc,_hcb,hrow5,hzero5,
    _h6,h7,_hQ7,_hQ8,hcrop7,h9,_hP9⟩ := hprefix
  have h3 : X 3=M++[17+exitCarry T 1,10,1,1,9,14,10,5,2,5,5] := by
    simpa only [hNsplit,List.append_assoc,List.cons_append,List.nil_append] using hrow3
  have hb7 : bounded (X 7) := (actual_edge27 k R hk h 7 (by decide)).1
  obtain ⟨_U7,_a7,_hP7,_ha7lo,_ha7hi,hP7one⟩ :=
    EightBulkPhaseThreeSeventeenEighteenCarryOne.phase3_seventeen_eighteen_carry_one
      X C (fun _ => 9) hOpen M P5 P7 (exitCarry T 1) (lowInAt 0 7)
      hcT (lowInAt_le 0 7) hb7 h3 hrow5 hzero5 h7
  have hc1 : c=1 := hc.trans hP7one
  have h9six : word 9++R 9=V9++[6,1,2,10,9,10,0,2] := by
    simpa only [hc1,Nat.reduceAdd] using h9
  obtain ⟨P15,Q15,P21,a,h15,hP15,_hLate,h21,hcarryProfile⟩ := hbase.2
  have h15eight : wordAt 0 15++R 15=Q15++[8,9,11,4] := by
    simpa only [hP15,List.append_assoc,List.cons_append,List.nil_append,
      wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h15
  have h9cut : wordAt 0 9++R 9=V9++[6,1,2,10,9,10,0,2] := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using h9six
  have hsteps9 : ∀ t, 9≤t → t<15 →
      Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t) (wordAt 0 (t+1)++R (t+1)) := by
    intro t _ht ht
    simpa only [right_frame_time,wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      actual_edge27 k R hk h t (Nat.lt_trans ht (by decide : 15<27))
  have h15b : bounded (wordAt 0 15++R 15) := by
    simpa only [wordAt_time,cutShift,Nat.mul_zero,Nat.zero_mod,Nat.add_zero] using
      (actual_edge27 k R hk h 15 (by decide)).1
  have hcQ15 : exitCarry Q15 (lowInAt 0 15)≤1 :=
    exit_bound Q15 (lowInAt 0 15) (lowInAt_le 0 15) (fun a ha => h15b a (by
      rw [h15eight]
      exact List.mem_append_left _ ha))
  have hQ15one := phase9_six_late_eight_carry_one 0 R V9 Q15 hsteps9 h9cut h15eight hcQ15
  have hcopy := hcarryProfile
  obtain ⟨P16,P17,P18,P19,P20,u,v,w,hu,hv,hw,_hub,_hvb,_hwb,hcases15,
    hcrop15,h16,h17,h18,h19,h20,_h21⟩ := hcopy
  have hu1 : u=1 := hu.trans hQ15one
  have hselect := one_case v w a (exitCarry P21 (lowInAt 0 21))
    (by simpa only [hu1] using hcases15)
  have hv1 : v=1 := hselect.1
  have hw1 : w=1 := hselect.2.1
  have ha2 : a=2 := hselect.2.2.1
  refine ⟨Q,hP,hprior,P7,P8,V9,Q15,P16,P17,P18,P19,P20,P21,
    h7,hP7one,hcrop7,h9six,h15eight,hQ15one,?_,hcrop15,?_,?_,?_,?_,?_,?_,?_,?_,hselect.2.2.2⟩
  · simpa only [ha2] using hcarryProfile
  · simpa only [hu1,Nat.reduceAdd] using h16
  · simpa only [hu1,Nat.reduceAdd] using h17
  · exact hv.symm.trans hv1
  · simpa only [hu1,hv1,Nat.reduceMul,Nat.reduceAdd] using h18
  · simpa only [hu1,hv1,Nat.reduceMul,Nat.reduceAdd] using h19
  · exact hw.symm.trans hw1
  · simpa only [hu1,hv1,hw1,Nat.reduceMul,Nat.reduceAdd] using h20
  · simpa only [ha2] using h21

theorem returning_cap_fourteen_fourteen_nine_carry_one
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (P : List Nat)
    (hroot : R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window (word 0++P) 1 1
      [(14+exitCarry (word 0++P) 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, word 0++P=Q++[13] ∧ RootProfile R Q := by
  exact returning_full_fourteen_fourteen_nine_carry_one k R hk h (word 0++P)
    (by simpa only [List.append_assoc] using congrArg (word 0++·) hroot) hzero

#print axioms returning_full_fourteen_fourteen_nine_carry_one
#print axioms returning_cap_fourteen_fourteen_nine_carry_one
end NeutralNineCap.EightBulkThirteenFourteenNineCarryOne
