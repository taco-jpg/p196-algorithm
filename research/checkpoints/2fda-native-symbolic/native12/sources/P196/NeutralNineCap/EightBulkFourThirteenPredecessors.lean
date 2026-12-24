import P196.NeutralNineCap.EightBulkFourThirteenArithmetic

/-! Actual e=0 fourth-prefix choices, keeping all original rows through
the first moving crop. Prefix carries are compared only after cancelling
the same suffix of the same physical row. -/
namespace NeutralNineCap.EightBulkFourThirteenPredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem image0 (a j c : Nat) (ha : a≤18) (hj : j≤1) (hc : c≤1) :
    evenTail [a,4+9*j,1,1,4] c 1 0=
      [4-j+(a+c)/10+(a+j)%10,5,2,5,5] := by
  have hq : (a+c)/10≤1 := by omega
  have hjbits : j=0 ∨ j=1 := by omega
  rcases hjbits with rfl|rfl
  · have hm : (4+(a+c)/10)%10=4+(a+c)/10 := Nat.mod_eq_of_lt (by omega)
    have hd : (4+(a+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
    simp [evenTail,digits,exitCarry,hm,hd]
  · have hm : (13+(a+c)/10)%10=3+(a+c)/10 := by omega
    have hd : (13+(a+c)/10)/10=1 := by omega
    simp [evenTail,digits,exitCarry,hm,hd]

private theorem image1 (s c : Nat) (hs : s≤9)
    (hreset : (s+c)/10=0) :
    oddTail [s,5,2,5] c 5=[2*s+c,10,4,10,10] := by
  have hm : (s+c)%10=s+c := Nat.mod_eq_of_lt (by omega)
  have hsmod : s%10=s := Nat.mod_eq_of_lt (by omega)
  have he : s+c+s=2*s+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hreset,hm,hsmod,he]

private theorem image2 (t c : Nat) (ht : t≤18) (hc : c≤1) :
    evenTail [t,10,4,10] c 1 0=
      [(t+c)/10+(t+1)%10,5,5,2] := by
  have hq : (t+c)/10≤1 := by omega
  have hm : (10+(t+c)/10)%10=(t+c)/10 := by omega
  have hd : (10+(t+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem image3 (b c : Nat) (hb : b≤9)
    (hreset : (b+c)/10=0) :
    oddTail [b,5,5] c 2=[2*b+c,10,10,4] := by
  have hm : (b+c)%10=b+c := Nat.mod_eq_of_lt (by omega)
  have hbmod : b%10=b := Nat.mod_eq_of_lt (by omega)
  have he : b+c+b=2*b+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hreset,hm,hbmod,he]

private theorem image4 (v c : Nat) (hv : v≤18) (hc : c≤1) :
    evenTail [v,10,10] c 0 4=
      [(v+c)/10+(v+1)%10,2,5] := by
  have hq : (v+c)/10≤1 := by omega
  have hm : (10+(v+c)/10)%10=(v+c)/10 := by omega
  have hd : (10+(v+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem image5 (w c : Nat) (hreset : (w+c)/10=0) :
    oddTail [w,2] c 5=[(w+c)%10+w%10,4,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hreset]

private theorem image6 (f c : Nat) (hf : f≤18) (hc : c≤1) :
    evenTail [f,4] c 1 0=[4+(f+c)/10+f%10,5] := by
  have hq : (f+c)/10≤1 := by omega
  have hm : (4+(f+c)/10)%10=4+(f+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hd : (4+(f+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem physical_route (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a j : Nat) (hj : j≤1)
    (hroot : word 0++R 0=P++[a,4+9*j,1,1,4]) :
    ∃ p : EightBulkFourThirteenArithmetic.Route,
      p.a=a ∧ p.j=j ∧
      ∃ P5 P7 : List Nat, word 5++R 5=P5++[p.w,2] ∧ exitCarry P5 0=p.c5 ∧
        word 7++R 7=P7++[p.g] ∧ exitCarry P7 (lowInAt 0 7)=p.c7 := by
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have bound (t : Nat) (ht : t<7) (Q S : List Nat)
      (hX : X t=Q++S) : exitCarry Q (C t)≤1 :=
    exit_bound Q (C t) (hW.low_binary t ht) (by
      intro z hz
      apply hW.source_bounded t ht z
      rw [hX]
      exact List.mem_append_left S hz)
  have hs0 : word 0++R 0=(P++[a])++[4+9*j,1,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hd : 4+9*j=4+0 ∨ 4+9*j=13+0 := by omega
  have hr := EightBulkFourThirteenCorridor.returning_full_remaining_fourth_corridor
    k R hk h (P++[a]) (4+9*j) 0 (by decide) hd hs0
  obtain ⟨Q1,_,Q3,_,Q5,_,hQ1,_,hQ3,_,hQ5,_,hcQ1,hcQ3,hcQ5⟩ := hr.route
  change X 1=Q1++[5,2,5] at hQ1
  change X 3=Q3++[5,5] at hQ3
  change X 5=Q5++[2] at hQ5
  change X 0=P++[a,4+9*j,1,1,4] at hroot
  have ha : a≤18 := hW.source_bounded 0 (by decide) a (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := bound 0 (by decide) P [a,4+9*j,1,1,4] hroot
  let s := 4-j+(a+c0)/10+(a+j)%10
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨P1,hP1⟩ := even_window_split P [4+9*j,1,1,4] a (C 0) 1 0 9
  have h1 : X 1=P1++[s,5,2,5] := by
    have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change P1++evenTail [a,4+9*j,1,1,4] c0 1 0=X 1++[5] at he
    rw [image0 a j c0 ha hj hc0] at he
    have hh : (P1++[s,5,2,5])++[5]=X 1++[5] := by
      simpa only [s,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := bound 1 (by decide) P1 [s,5,2,5] h1
  have hp1 : Q1=P1++[s] := by
    have he : Q1++[5,2,5]=(P1++[s])++[5,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right he
  have hz1 : (s+c1)/10=0 := by
    rw [hp1,exit_append] at hcQ1
    simpa only [exitCarry,c1,C] using hcQ1
  have hs : s≤9 := by omega
  let t := 2*s+c1
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [s,5,2,5] (C 1) 5
  have h2 : X 2=P2++[t,10,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [s,5,2,5] c1 5=X 2++[10] at he
    rw [image1 s c1 hs hz1] at he
    have hh : (P2++[t,10,4,10])++[10]=X 2++[10] := by
      simpa only [t,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have ht : t≤18 := hW.source_bounded 2 (by decide) t (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := bound 2 (by decide) P2 [t,10,4,10] h2
  let b := (t+c2)/10+(t+1)%10
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [10,4,10] t (C 2) 1 0 9
  have h3 : X 3=P3++[b,5,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [t,10,4,10] c2 1 0=X 3++[2] at he
    rw [image2 t c2 ht hc2] at he
    have hh : (P3++[b,5,5])++[2]=X 3++[2] := by
      simpa only [b,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := bound 3 (by decide) P3 [b,5,5] h3
  have hp3 : Q3=P3++[b] := by
    have he : Q3++[5,5]=(P3++[b])++[5,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right he
  have hz3 : (b+c3)/10=0 := by
    rw [hp3,exit_append] at hcQ3
    simpa only [exitCarry,c3,C] using hcQ3
  have hb : b≤9 := by omega
  let v := 2*b+c3
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P3 [b,5,5] (C 3) 2
  have h4 : X 4=P4++[v,10,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [b,5,5] c3 2=X 4++[4] at he
    rw [image3 b c3 hb hz3] at he
    have hh : (P4++[v,10,10])++[4]=X 4++[4] := by
      simpa only [v,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hv : v≤18 := hW.source_bounded 4 (by decide) v (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := bound 4 (by decide) P4 [v,10,10] h4
  let w := (v+c4)/10+(v+1)%10
  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [10,10] v (C 4) 0 4 9
  have h5 : X 5=P5++[w,2] := by
    have he := hP5.symm.trans hw4
    change P5++evenTail [v,10,10] c4 0 4=X 5++[5] at he
    rw [image4 v c4 hv hc4] at he
    have hh : (P5++[w,2])++[5]=X 5++[5] := by
      simpa only [w,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := bound 5 (by decide) P5 [w,2] h5
  have hp5 : Q5=P5++[w] := by
    have he : Q5++[2]=(P5++[w])++[2] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ5.symm.trans h5
    exact List.append_cancel_right he
  have hz5 : (w+c5)/10=0 := by
    rw [hp5,exit_append] at hcQ5
    simpa only [exitCarry,c5,C] using hcQ5
  let f := (w+c5)%10+w%10
  have hw5 := hW.window5
  rw [h5] at hw5
  obtain ⟨P6,hP6⟩ := odd_window_split P5 [w,2] (C 5) 5
  have h6 : X 6=P6++[f,4] := by
    have he := hP6.symm.trans hw5
    change P6++oddTail [w,2] c5 5=X 6++[10] at he
    rw [image5 w c5 hz5] at he
    have hh : (P6++[f,4])++[10]=X 6++[10] := by
      simpa only [f,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hf : f≤18 := hW.source_bounded 6 (by decide) f (by rw [h6]; simp)
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := bound 6 (by decide) P6 [f,4] h6
  let g := 4+(f+c6)/10+f%10
  have hw6 := hW.window6
  rw [h6] at hw6
  obtain ⟨P7,hP7⟩ := even_window_split P6 [4] f (C 6) 1 0 9
  have h7row : X 7=P7++[g] := by
    have he := hP7.symm.trans (by simpa only [Nat.zero_add] using hw6)
    change P7++evenTail [f,4] c6 1 0=X 7++[5] at he
    rw [image6 f c6 hf hc6] at he
    have hh : (P7++[g])++[5]=X 7++[5] := by
      simpa only [g,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have e7 := existingCorridorActualEdge k R hk h 7 (by decide)
  have e8 := existingCorridorActualEdge k R hk h 8 (by decide)
  have e9 := existingCorridorActualEdge k R hk h 9 (by decide)
  have e10 := existingCorridorActualEdge k R hk h 10 (by decide)
  let c7 := exitCarry P7 (lowInAt 0 7)
  have hc7 : c7≤1 := exit_bound P7 (lowInAt 0 7) (lowInAt_le 0 7) (by
    intro z hz
    apply e7.1 z
    change z∈X 7
    rw [h7row]
    exact List.mem_append_left [g] hz)
  have hcrop := EightBulkCropPredecessor.first_crop_source_terminal 0
    (R 7) (R 8) (R 9) (R 10) (R 11) P7 g h7row e7 e8 e9 e10
  let p : EightBulkFourThirteenArithmetic.Route := {
    a := a
    j := j
    c0 := c0
    c1 := c1
    c2 := c2
    c3 := c3
    c4 := c4
    c5 := c5
    c6 := c6
    c7 := c7
    s := s
    t := t
    b := b
    v := v
    w := w
    f := f
    g := g
    a_le := ha
    j_le := hj
    c0_le := hc0
    c1_le := hc1
    c2_le := hc2
    c3_le := hc3
    c4_le := hc4
    c5_le := hc5
    c6_le := hc6
    c7_le := hc7
    t_le := ht
    v_le := hv
    f_le := hf
    s_eq := rfl
    t_eq := rfl
    b_eq := rfl
    v_eq := rfl
    w_eq := rfl
    w_reset := hz5
    f_eq := rfl
    g_eq := rfl
    crop := hcrop }
  exact ⟨p,rfl,rfl,P5,P7,h5,rfl,h7row,rfl⟩

/-- The actual predecessor alphabet and phase5/phase7 carries for
fourth coefficient4 or13. The same complete return is retained. -/
theorem returning_full_four_thirteen_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a j : Nat) (hj : j≤1)
    (hroot : word 0++R 0=P++[a,4+9*j,1,1,4]) :
    (a≤3 ∨ (10≤a ∧ a≤12) ∨ (j=1 ∧ a=9)) ∧
    ∃ P5 w, word 5++R 5=P5++[w,2] ∧
      ((w=0 ∧ exitCarry P5 0=1) ∨ (w=1 ∧ exitCarry P5 0=1) ∨
        (w=5 ∧ exitCarry P5 0=0) ∨ (w=6 ∧ exitCarry P5 0=0)) ∧
      ∃ P7 g, word 7++R 7=P7++[g] ∧
        exitCarry P7 (lowInAt 0 7)=0 ∧ (g=5 ∨ g=7) := by
  obtain ⟨p,ha,hj',P5,P7,h5,hc5,h7,hc7⟩ := physical_route k R hk h P a j hj hroot
  have ho := EightBulkFourThirteenArithmetic.route_options p
  have hg : p.g=5 ∨ p.g=7 := by
    have hc := ho.2.2
    rcases p.crop with h0|h2|h5|h7 <;> omega
  refine ⟨?_,P5,p.w,h5,?_,P7,p.g,h7,hc7.trans ho.2.2,hg⟩
  · simpa only [ha,hj'] using ho.1
  · simpa only [hc5] using ho.2.1

/-- The free-cap statement keeps the complete eight-cell collar. -/
theorem returning_cap_four_thirteen_predecessors
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a j : Nat) (hj : j≤1)
    (hroot : R 0=P++[a,4+9*j,1,1,4]) :
    (a≤3 ∨ (10≤a ∧ a≤12) ∨ (j=1 ∧ a=9)) ∧
    ∃ P5 w, word 5++R 5=P5++[w,2] ∧
      ((w=0 ∧ exitCarry P5 0=1) ∨ (w=1 ∧ exitCarry P5 0=1) ∨
        (w=5 ∧ exitCarry P5 0=0) ∨ (w=6 ∧ exitCarry P5 0=0)) ∧
      ∃ P7 g, word 7++R 7=P7++[g] ∧
        exitCarry P7 (lowInAt 0 7)=0 ∧ (g=5 ∨ g=7) := by
  apply returning_full_four_thirteen_predecessors k R hk h (word 0++P) a j hj
  rw [hroot,List.append_assoc]

#print axioms returning_full_four_thirteen_predecessors
#print axioms returning_cap_four_thirteen_predecessors
end NeutralNineCap.EightBulkFourThirteenPredecessors
