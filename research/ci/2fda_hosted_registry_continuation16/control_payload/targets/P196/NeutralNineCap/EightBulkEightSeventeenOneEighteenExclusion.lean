import P196.NeutralNineCap.EightBulkOneEighteenNinePredecessors
import P196.NeutralNineCap.EightBulkSixSixCorridor

/-! The v8/v17 alternatives before the original one-eighteen suffix
force two actual zero-prefix exits. One more genuine phase1 predecessor
then reaches the forbidden phase5 [10,6,6,2] corridor. -/
namespace NeutralNineCap.EightBulkEightSeventeenOneEighteenExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem opening_prefix_bound
    (X : Nat → List Nat) (C J : Nat → Nat) (h : OpeningWindows X C J)
    (t : Nat) (ht : t<7) (P S : List Nat) (hs : X t=P++S) :
    exitCarry P (C t)≤1 :=
  exit_bound P (C t) (h.low_binary t ht) (by
    intro z hz
    apply h.source_bounded t ht z
    rw [hs]
    exact List.mem_append_left S hz)

private theorem binary_options (c : Nat) (hc : c≤1) : c=0 ∨ c=1 := by
  omega

private theorem root_image (u v c : Nat)
    (hu : u=1 ∨ u=10) (hv : v=8 ∨ v=17) (hc : c≤1) :
    evenTail [u,v,1,18,12,1,4] c 1 0=[9,9,10,12,4,5,5] := by
  have hq1 : (1+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hq10 : (10+c)/10=1 := by omega
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
    simp [evenTail,digits,exitCarry,hq1,hq10]

private theorem image1 (c : Nat) (hc : c≤1) :
    oddTail [9,9,10,12,4,5] c 5=
      [(9+c)%10,(9+c)%10,1+c,5,9,10,10] := by
  have hq : (9+c)/10=c := by omega
  have hd : (10+c)/10=1 := by omega
  have hm : (10+c)%10=c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hd,hm] <;> omega

private theorem image2_zero_zero (c : Nat) (hc : c≤1) :
    evenTail [0,0,2,5,9,10] c 1 0=[0,2,7,15,0,2] := by
  have hd : c/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd]

private theorem image2_nine_nine (c : Nat) (hc : c≤1) :
    evenTail [9,9,1,5,9,10] c 1 0=
      [(9+c)%10+9,10+c,6,15,0,2] := by
  have hq : (9+c)/10=c := by omega
  have hd : (1+c)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+c)%10=1+c := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hq,hd,hm] <;> omega

private theorem ten_option_carry (c : Nat)
    (h : 10+c=9 ∨ 10+c=10) : c=0 := by
  omega

private theorem phase_one_prefix_nonempty (P R1 : List Nat)
    (h : word 1++R1=P++[9,9,10,12,4,5]) : P≠[] := by
  intro hn
  have hl := congrArg List.length h
  have hbulk : (word 1).length=8 := by rfl
  simp only [hn,List.length_append,hbulk,List.length_cons,List.length_nil] at hl
  omega

private theorem quotient_zero_lt (b e : Nat)
    (h : (b+e)/10=0) : b+e<10 := by
  omega

private theorem summand_small (b e : Nat) (h : b+e<10) : b≤9 := by
  omega

private theorem image1_long (b e : Nat) (h : b+e<10) :
    oddTail [b,9,9,10,12,4,5] e 5=
      [(b+e)%10+(b+1)%10,9,9,1,5,9,10,10] := by
  have hd : (b+e)/10=0 := Nat.div_eq_of_lt h
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd]

private theorem positive_odd_lead (b e : Nat) (h : b+e<10) :
    1≤(b+e)%10+(b+1)%10 := by
  by_cases hb9 : b=9
  · have he0 : e=0 := by omega
    simp only [hb9,he0,Nat.add_zero,Nat.reduceMod,Nat.reduceAdd] <;> decide
  · have hb : b+1<10 := by omega
    have hm : (b+e)%10=b+e := Nat.mod_eq_of_lt h
    have hm' : (b+1)%10=b+1 := Nat.mod_eq_of_lt hb
    rw [hm,hm']
    omega

private theorem image2_long (B e : Nat) (h : B+e<10) :
    evenTail [B,9,9,1,5,9,10] e 1 0=[9+B,18,10,6,15,0,2] := by
  have hd : (B+e)/10=0 := Nat.div_eq_of_lt h
  have hm : B%10=B := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem shifted_bounds (B : Nat) (hl : 1≤B) (hu : B≤9) :
    10≤9+B ∧ 9+B≤18 := by
  omega

private theorem image3_long (E c : Nat)
    (hE : 10≤E ∧ E≤18) (hc : c≤1) :
    oddTail [E,18,10,6,15,0] c 2=
      [(E+c)%10+(E+1)%10,18,1,14,10,1,4] := by
  have hd : (E+c)/10=1 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd]

private theorem image4_long (F c : Nat) (hF : F≤18) (hc : c≤1) :
    evenTail [F,18,1,14,10,1] c 0 4=
      [8+(F+c)/10+(F+1)%10,10,6,6,2,5] := by
  have hq : (F+c)/10≤1 := by omega
  have hd : (18+(F+c)/10)/10=1 := by omega
  have hm : (18+(F+c)/10)%10=8+(F+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

/-- The two v8/v17 alternatives force an impossible actual phase5 corridor. -/
theorem returning_full_not_eight_seventeen_one_eighteen_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (v : Nat) (hv : v=8 ∨ v=17)
    (hroot : word 0++R 0=P0++[v,1,18,12,1,4]) : False := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingClosingOpeningWindows k R hk h
  obtain ⟨P,u,hP,hu⟩ :=
    EightBulkOneEighteenNinePredecessors.returning_full_eight_seventeen_prefix
      k R hk h P0 v hv hroot
  have h0 : X 0=P++[u,v,1,18,12,1,4] := by
    simpa only [hP,List.append_assoc,List.singleton_append] using hroot
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := opening_prefix_bound X C _ hW 0 (by decide) P _ h0
  obtain ⟨P1,hw0⟩ := even_window_split P [v,1,18,12,1,4] u (C 0) 1 0 9
  have h1 : X 1=P1++[9,9,10,12,4,5] := by
    have he := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
    change P1++evenTail [u,v,1,18,12,1,4] c0 1 0=X 1++[5] at he
    rw [root_image u v c0 hu hv hc0] at he
    have hh : (P1++[9,9,10,12,4,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hr := EightBulkOneEighteenSixth.returning_full_one_eighteen_sixth_route
    k R hk h P0 v hroot
  change EightBulkOneEighteenSixth.Route X C v at hr
  obtain ⟨_,V3,_,_,d,_,_,_,_,hroute3,_,_,hcases⟩ := hr
  have hdopts : d=9 ∨ d=10 := by
    rcases hcases with hlo|hhi
    · rcases hlo with ⟨_,_,_,_,_,hlo⟩
      have hnot : ¬EightBulkOneEighteenSixth.LowOptions v := by
        rcases hv with rfl|rfl <;> decide
      exact False.elim (hnot hlo)
    · exact hhi.2.2.2.1
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := opening_prefix_bound X C _ hW 1 (by decide) P1 _ h1
  let Z := (9+c1)%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [9,9,10,12,4,5] (C 1) 5
  have h2 : X 2=P2++[Z,Z,1+c1,5,9,10] := by
    have he := hw1.symm.trans (by simpa only [h1] using hW.window1)
    change P2++oddTail [9,9,10,12,4,5] c1 5=X 2++[10] at he
    rw [image1 c1 hc1] at he
    have hh : (P2++[Z,Z,1+c1,5,9,10])++[10]=X 2++[10] := by
      simpa only [Z,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := opening_prefix_bound X C _ hW 2 (by decide) P2 _ h2
  have hc10 : c1=0 := by
    rcases binary_options c1 hc1 with hc10|hc11
    · exact hc10
    · have h2bad : X 2=P2++[0,0,2,5,9,10] := by
        simpa only [Z,hc11,Nat.reduceAdd,Nat.reduceMod] using h2
      obtain ⟨Q3,hw2⟩ := even_window_split P2 [0,2,5,9,10] 0 (C 2) 1 0 9
      have h3bad : X 3=Q3++[0,2,7,15,0] := by
        have he := hw2.symm.trans (by simpa only [h2bad,Nat.zero_add] using hW.window2)
        change Q3++evenTail [0,0,2,5,9,10] c2 1 0=X 3++[2] at he
        rw [image2_zero_zero c2 hc2] at he
        have hh : (Q3++[0,2,7,15,0])++[2]=X 3++[2] := by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
        exact (List.append_cancel_right hh).symm
      have hh : ((V3++[d])++[6])++[15,0]=
          ((Q3++[0,2])++[7])++[15,0] := by
        simpa only [List.append_assoc,List.cons_append,List.nil_append]
          using hroute3.symm.trans h3bad
      have hlast := congrArg (fun L : List Nat => L.getLastD 0)
        (List.append_cancel_right hh)
      have h67 : (6:Nat)=7 := by
        simpa only [List.getLastD_concat] using hlast
      exact False.elim ((by decide : (6:Nat)≠7) h67)
  have h2nine : X 2=P2++[9,9,1,5,9,10] := by
    simpa only [Z,hc10,Nat.add_zero,Nat.reduceMod] using h2
  obtain ⟨P3,hw2⟩ := even_window_split P2 [9,1,5,9,10] 9 (C 2) 1 0 9
  have h3 : X 3=P3++[(9+c2)%10+9,10+c2,6,15,0] := by
    have he := hw2.symm.trans (by simpa only [h2nine,Nat.zero_add] using hW.window2)
    change P3++evenTail [9,9,1,5,9,10] c2 1 0=X 3++[2] at he
    rw [image2_nine_nine c2 hc2] at he
    have hh : (P3++[(9+c2)%10+9,10+c2,6,15,0])++[2]=X 3++[2] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hd : d=10+c2 := by
    have hh : (V3++[d])++[6,15,0]=
        (P3++[(9+c2)%10+9,10+c2])++[6,15,0] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append]
        using hroute3.symm.trans h3
    have hlast := congrArg (fun L : List Nat => L.getLastD 0)
      (List.append_cancel_right hh)
    simpa only [List.getLastD_concat] using hlast
  have hc20 : c2=0 := ten_option_carry c2 (by simpa only [hd] using hdopts)
  have hP1ne : P1≠[] := phase_one_prefix_nonempty P1 (R 1) h1
  rcases List.eq_nil_or_concat P1 with hn|⟨U1,b,hP1⟩
  · exact False.elim (hP1ne hn)
  · rw [List.concat_eq_append] at hP1
    have h1long : X 1=U1++[b,9,9,10,12,4,5] := by
      simpa only [hP1,List.append_assoc,List.singleton_append] using h1
    let e1 := exitCarry U1 (C 1)
    have hq1 : (b+e1)/10=0 := by
      have hh : exitCarry P1 (C 1)=0 := hc10
      simpa only [hP1,exit_append,exitCarry] using hh
    have hbsmall := quotient_zero_lt b e1 hq1
    let B := (b+e1)%10+(b+1)%10
    have hBpos : 1≤B := positive_odd_lead b e1 hbsmall
    obtain ⟨U2,hw1long⟩ := odd_window_split U1 [b,9,9,10,12,4,5] (C 1) 5
    have h2long : X 2=U2++[B,9,9,1,5,9,10] := by
      have he := hw1long.symm.trans (by simpa only [h1long] using hW.window1)
      change U2++oddTail [b,9,9,10,12,4,5] e1 5=X 2++[10] at he
      rw [image1_long b e1 hbsmall] at he
      have hh : (U2++[B,9,9,1,5,9,10])++[10]=X 2++[10] := by
        simpa only [B,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hP2 : P2=U2++[B] := by
      have hh : P2++[9,9,1,5,9,10]=(U2++[B])++[9,9,1,5,9,10] := by
        simpa only [List.append_assoc,List.singleton_append] using h2nine.symm.trans h2long
      exact List.append_cancel_right hh
    let e2 := exitCarry U2 (C 2)
    have hq2 : (B+e2)/10=0 := by
      have hh : exitCarry P2 (C 2)=0 := hc20
      simpa only [hP2,exit_append,exitCarry] using hh
    have hBsmall := quotient_zero_lt B e2 hq2
    have hBbound : B≤9 := summand_small B e2 hBsmall
    let E := 9+B
    have hE : 10≤E ∧ E≤18 := shifted_bounds B hBpos hBbound
    obtain ⟨U3,hw2long⟩ := even_window_split U2 [9,9,1,5,9,10] B (C 2) 1 0 9
    have h3long : X 3=U3++[E,18,10,6,15,0] := by
      have he := hw2long.symm.trans (by
        simpa only [h2long,Nat.zero_add] using hW.window2)
      change U3++evenTail [B,9,9,1,5,9,10] e2 1 0=X 3++[2] at he
      rw [image2_long B e2 hBsmall] at he
      have hh : (U3++[E,18,10,6,15,0])++[2]=X 3++[2] := by
        simpa only [E,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    let e3 := exitCarry U3 (C 3)
    have he3 : e3≤1 := opening_prefix_bound X C _ hW 3 (by decide) U3 _ h3long
    let F := (E+e3)%10+(E+1)%10
    obtain ⟨U4,hw3⟩ := odd_window_split U3 [E,18,10,6,15,0] (C 3) 2
    have h4 : X 4=U4++[F,18,1,14,10,1] := by
      have he := hw3.symm.trans (by simpa only [h3long] using hW.window3)
      change U4++oddTail [E,18,10,6,15,0] e3 2=X 4++[4] at he
      rw [image3_long E e3 hE he3] at he
      have hh : (U4++[F,18,1,14,10,1])++[4]=X 4++[4] := by
        simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hF : F≤18 := hW.source_bounded 4 (by decide) F (by rw [h4]; simp)
    let e4 := exitCarry U4 (C 4)
    have he4 : e4≤1 := opening_prefix_bound X C _ hW 4 (by decide) U4 _ h4
    let G := 8+(F+e4)/10+(F+1)%10
    obtain ⟨U5,hw4⟩ := even_window_split U4 [18,1,14,10,1] F (C 4) 0 4 9
    have h5 : X 5=U5++[G,10,6,6,2] := by
      have he := hw4.symm.trans (by simpa only [h4] using hW.window4)
      change U5++evenTail [F,18,1,14,10,1] e4 0 4=X 5++[5] at he
      rw [image4_long F e4 hF he4] at he
      have hh : (U5++[G,10,6,6,2])++[5]=X 5++[5] := by
        simpa only [G,List.append_assoc,List.cons_append,List.nil_append] using he
      exact (List.append_cancel_right hh).symm
    have hs5 : wordAt 0 5++R 5=(U5++[G])++[10,6,6,2] := by
      change X 5=(U5++[G])++[10,6,6,2]
      simpa only [List.append_assoc,List.singleton_append] using h5
    have hsteps : ∀ t, 5≤t → t<15 →
        Accept (rightFrameAtCut 0 t) (wordAt 0 t++R t)
          (wordAt 0 (t+1)++R (t+1)) := by
      intro t _ ht
      simpa only [wordAt_time,right_frame_time,cutShift,Nat.mul_zero,
        Nat.zero_mod,Nat.add_zero] using
        (existingCorridorMiddleEdge k R hk h t (Nat.lt_trans ht (by decide : 15<19)))
    have hbad : (10:Nat)=9 :=
      (EightBulkSixSixCorridor.phase5_small_six_six_corridor
        0 R (U5++[G]) 10 (by decide) hs5 hsteps).1
    exact (by decide : (10:Nat)≠9) hbad

theorem returning_cap_not_eight_seventeen_one_eighteen_tail
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (v : Nat) (hv : v=8 ∨ v=17)
    (hroot : R 0=P0++[v,1,18,12,1,4]) : False := by
  apply returning_full_not_eight_seventeen_one_eighteen_tail
    k R hk h (word 0++P0) v hv
  simp only [hroot,List.append_assoc]

#print axioms returning_full_not_eight_seventeen_one_eighteen_tail
#print axioms returning_cap_not_eight_seventeen_one_eighteen_tail
end NeutralNineCap.EightBulkEightSeventeenOneEighteenExclusion
