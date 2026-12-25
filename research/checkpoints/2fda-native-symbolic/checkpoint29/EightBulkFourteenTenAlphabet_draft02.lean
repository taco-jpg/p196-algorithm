import Lean.PrivateName
import P196.NeutralNineCap.EightBulkFiveFourteenPredecessors
import P196.NeutralNineCap.EightBulkTenCorridorTransport
import P196.NeutralNineCap.EightBulkFourteenTenPredecessors

/-! The accepted fifth/fourteenth scalar certificate is applied to the
actual third-ten opening rows and intersected with the actual closing
bound. The original return and all cut edges remain unchanged. -/
namespace NeutralNineCap.EightBulkFourteenTenAlphabet
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingFourteenTenImage1" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFiveFourteenPredecessors
    `NeutralNineCap.EightBulkFiveFourteenPredecessors.image1))

macro "existingFourteenTenImage2" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFiveFourteenPredecessors
    `NeutralNineCap.EightBulkFiveFourteenPredecessors.image2))

macro "existingFourteenTenImage3" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFiveFourteenPredecessors
    `NeutralNineCap.EightBulkFiveFourteenPredecessors.image3))

macro "existingFourteenTenImage4" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFiveFourteenPredecessors
    `NeutralNineCap.EightBulkFiveFourteenPredecessors.image4))

macro "existingFourteenTenImage5" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFiveFourteenPredecessors
    `NeutralNineCap.EightBulkFiveFourteenPredecessors.image5))

macro "existingFourteenTenImage6" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFiveFourteenPredecessors
    `NeutralNineCap.EightBulkFiveFourteenPredecessors.image6))

private theorem image0 (a c : Nat) (ha : a≤18) (hc : c≤1) :
    evenTail [a,14,10,1,4] c 1 0=
      [4+(a+c)/10+(a+1)%10,6,2,5,5] := by
  have hq : (a+c)/10≤1 := by omega
  have hm : (14+(a+c)/10)%10=4+(a+c)/10 := by omega
  have hd : (14+(a+c)/10)/10=1 := by omega
  simp [evenTail,digits,exitCarry,hm,hd]

private theorem physical_route (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : word 0++R 0=P++[a,14,10,1,4]) :
    ∃ p : EightBulkFiveFourteenArithmetic.Route,
      p.a=a ∧ p.j=1 ∧ p.c0=exitCarry P 1 ∧
      ∃ P1 P5 : List Nat,
        word 1++R 1=P1++[p.s,6,2,5] ∧ exitCarry P1 0=p.c1 ∧
        word 5++R 5=P5++[p.w,6] ∧ exitCarry P5 0=p.c5 := by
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
  have hs0 : word 0++R 0=(P++[a])++[13+1,10,1,4] := by
    simpa only [Nat.reduceAdd,List.append_assoc,List.singleton_append] using hroot
  have hr := EightBulkTenCorridorTransport.returning_full_third_ten_corridor
    k R hk h (P++[a]) 1 (by decide) hs0
  obtain ⟨Q1,_,Q3,_,Q5,_,hQ1,_,hQ3,_,hQ5,_,hcQ1,hcQ3,hcQ5⟩ := hr.route
  change X 1=Q1++[6,2,5] at hQ1
  change X 3=Q3++[7,5] at hQ3
  change X 5=Q5++[6] at hQ5
  change X 0=P++[a,14,10,1,4] at hroot
  have ha : a≤18 := hW.source_bounded 0 (by decide) a (by rw [hroot]; simp)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := bound 0 (by decide) P [a,14,10,1,4] hroot
  let s := 4+(a+c0)/10+(a+1)%10
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨P1,hP1⟩ := even_window_split P [14,10,1,4] a (C 0) 1 0 9
  have h1 : X 1=P1++[s,6,2,5] := by
    have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change P1++evenTail [a,14,10,1,4] c0 1 0=X 1++[5] at he
    rw [image0 a c0 ha hc0] at he
    have hh : (P1++[s,6,2,5])++[5]=X 1++[5] := by
      simpa only [s,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := bound 1 (by decide) P1 [s,6,2,5] h1
  have hp1 : Q1=P1++[s] := by
    have he : Q1++[6,2,5]=(P1++[s])++[6,2,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ1.symm.trans h1
    exact List.append_cancel_right he
  have hz1 : (s+c1)/10=0 := by
    rw [hp1,exit_append] at hcQ1
    simpa only [exitCarry,c1,C] using hcQ1
  have hs : s≤9 := by omega
  let t := 2*s+c1
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [s,6,2,5] (C 1) 5
  have h2 : X 2=P2++[t,12,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [s,6,2,5] c1 5=X 2++[10] at he
    rw [existingFourteenTenImage1 s c1 hs hz1] at he
    have hh : (P2++[t,12,4,10])++[10]=X 2++[10] := by
      simpa only [t,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have ht : t≤18 := hW.source_bounded 2 (by decide) t (by rw [h2]; simp)
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := bound 2 (by decide) P2 [t,12,4,10] h2
  let b := 2+(t+c2)/10+(t+1)%10
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [12,4,10] t (C 2) 1 0 9
  have h3 : X 3=P3++[b,7,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [t,12,4,10] c2 1 0=X 3++[2] at he
    rw [existingFourteenTenImage2 t c2 ht hc2] at he
    have hh : (P3++[b,7,5])++[2]=X 3++[2] := by
      simpa only [b,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := bound 3 (by decide) P3 [b,7,5] h3
  have hp3 : Q3=P3++[b] := by
    have he : Q3++[7,5]=(P3++[b])++[7,5] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ3.symm.trans h3
    exact List.append_cancel_right he
  have hz3 : (b+c3)/10=0 := by
    rw [hp3,exit_append] at hcQ3
    simpa only [exitCarry,c3,C] using hcQ3
  have hb : b≤9 := by omega
  let v := 2*b+c3
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P3 [b,7,5] (C 3) 2
  have h4 : X 4=P4++[v,14,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [b,7,5] c3 2=X 4++[4] at he
    rw [existingFourteenTenImage3 b c3 hb hz3] at he
    have hh : (P4++[v,14,10])++[4]=X 4++[4] := by
      simpa only [v,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hv : v≤18 := hW.source_bounded 4 (by decide) v (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := bound 4 (by decide) P4 [v,14,10] h4
  let w := 4+(v+c4)/10+(v+1)%10
  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [14,10] v (C 4) 0 4 9
  have h5 : X 5=P5++[w,6] := by
    have he := hP5.symm.trans hw4
    change P5++evenTail [v,14,10] c4 0 4=X 5++[5] at he
    rw [existingFourteenTenImage4 v c4 hv hc4] at he
    have hh : (P5++[w,6])++[5]=X 5++[5] := by
      simpa only [w,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := bound 5 (by decide) P5 [w,6] h5
  have hp5 : Q5=P5++[w] := by
    have he : Q5++[6]=(P5++[w])++[6] := by
      simpa only [List.append_assoc,List.singleton_append] using hQ5.symm.trans h5
    exact List.append_cancel_right he
  have hz5 : (w+c5)/10=1 := by
    rw [hp5,exit_append] at hcQ5
    simpa only [exitCarry,c5,C] using hcQ5
  let f := (w+c5)%10+w%10
  have hw5 := hW.window5
  rw [h5] at hw5
  obtain ⟨P6,hP6⟩ := odd_window_split P5 [w,6] (C 5) 5
  have h6 : X 6=P6++[f,13] := by
    have he := hP6.symm.trans hw5
    change P6++oddTail [w,6] c5 5=X 6++[10] at he
    rw [existingFourteenTenImage5 w c5 hz5] at he
    have hh : (P6++[f,13])++[10]=X 6++[10] := by
      simpa only [f,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  have hf : f≤18 := hW.source_bounded 6 (by decide) f (by rw [h6]; simp)
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := bound 6 (by decide) P6 [f,13] h6
  let g := 3+(f+c6)/10+(f+1)%10
  have hw6 := hW.window6
  rw [h6] at hw6
  obtain ⟨P7,hP7⟩ := even_window_split P6 [13] f (C 6) 1 0 9
  have h7row : X 7=P7++[g] := by
    have he := hP7.symm.trans (by simpa only [Nat.zero_add] using hw6)
    change P7++evenTail [f,13] c6 1 0=X 7++[5] at he
    rw [existingFourteenTenImage6 f c6 hf hc6] at he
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
  let p : EightBulkFiveFourteenArithmetic.Route := {
    a := a
    j := 1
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
    j_le := by decide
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
    w_carry := hz5
    f_eq := rfl
    g_eq := rfl
    crop := hcrop }
  exact ⟨p,rfl,rfl,rfl,P1,P5,h1,rfl,h5,rfl⟩

/-- The genuine opening and closing rows permit only1 or9 immediately
before [14,10,1,4], with the retained phase5 witnesses. -/
theorem returning_full_fourteen_ten_alphabet
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : word 0++R 0=P++[a,14,10,1,4]) :
    (a=1 ∨ a=9) ∧
    ∃ P5 w, word 5++R 5=P5++[w,6] ∧ exitCarry P5 0=1 ∧ (w=10 ∨ w=11) := by
  obtain ⟨p,ha,hj,_,_,P5,_,_,h5,hc5⟩ := physical_route k R hk h P a hroot
  have ho := EightBulkFiveFourteenArithmetic.route_options p
  have hb := EightBulkFourteenTenPredecessors.returning_full_fourteen_ten_predecessor_options
    k R hk h P a hroot
  refine ⟨?_,P5,p.w,h5,hc5.trans ho.2.2.1,ho.2.2.2.2⟩
  have haopt : a=1 ∨ a=10 ∨ a=9 := by
    rcases ho.1 with h1|h10|h9
    · exact Or.inl (ha.symm.trans h1)
    · exact Or.inr (Or.inl (ha.symm.trans h10))
    · exact Or.inr (Or.inr (ha.symm.trans h9.2))
  omega

theorem returning_cap_fourteen_ten_alphabet
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat) (hroot : R 0=P++[a,14,10,1,4]) :
    (a=1 ∨ a=9) ∧
    ∃ P5 w, word 5++R 5=P5++[w,6] ∧ exitCarry P5 0=1 ∧ (w=10 ∨ w=11) := by
  apply returning_full_fourteen_ten_alphabet k R hk h (word 0++P) a
  simp only [hroot,List.append_assoc]


private theorem route_nine_zero (p : EightBulkFiveFourteenArithmetic.Route)
    (ha : p.a=9) (hj : p.j=1) : p.c0=0 := by
  have hc0 := p.c0_le
  have hc2 := p.c2_le
  have hc3 := p.c3_le
  have hc4 := p.c4_le
  have hc5 := p.c5_le
  have hc1 := (EightBulkFiveFourteenArithmetic.route_options p).2.1
  apply Classical.byContradiction
  intro hn
  have hc01 : p.c0=1 := by omega
  have hs5 : p.s=5 := by
    simpa only [ha,hj,hc01,Nat.reduceSub,Nat.reduceAdd,Nat.reduceDiv,
      Nat.reduceMod,Nat.add_zero] using p.s_eq
  have ht11 : p.t=11 := by
    simpa only [hs5,hc1,Nat.reduceMul,Nat.reduceAdd] using p.t_eq
  have hd : (p.t+p.c2)/10=1 := by omega
  have hb5 : p.b=5 := by
    have he := p.b_eq
    rw [hd] at he
    simpa only [ht11,Nat.reduceAdd,Nat.reduceMod] using he
  have hv : 10≤p.v ∧ p.v≤11 := by
    have he := p.v_eq
    rw [hb5] at he
    omega
  have hdv : (p.v+p.c4)/10=1 := by omega
  have hmv : (p.v+1)%10=p.v-9 := by omega
  have hw7 : p.w≤7 := by
    have he := p.w_eq
    rw [hdv,hmv] at he
    omega
  have he := p.w_carry
  omega

private theorem opening_prefix_rows
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : word 0++R 0=P++[a,14,10,1,4]) :
    ∃ P1 s,
      word 1++R 1=P1++[s,6,2,5] ∧ exitCarry P1 0=1 ∧
      ((a=1 ∧ s=6) ∨ (a=9 ∧ s=4 ∧ exitCarry P 1=0)) := by
  obtain ⟨p,ha,hj,hc0,P1,_,h1,hc1,_,_⟩ :=
    physical_route k R hk h P a hroot
  have ho := EightBulkFiveFourteenArithmetic.route_options p
  have hopt := (returning_full_fourteen_ten_alphabet k R hk h P a hroot).1
  refine ⟨P1,p.s,h1,hc1.trans ho.2.1,?_⟩
  rcases hopt with ha1|ha9
  · have hpa : p.a=1 := ha.trans ha1
    have hcb := p.c0_le
    have hd : (p.a+p.c0)/10=0 := by omega
    have hs : p.s=6 := by
      have he := p.s_eq
      rw [hd] at he
      simpa only [hpa,hj,Nat.reduceSub,Nat.reduceAdd,Nat.reduceMod,
        Nat.add_zero] using he
    exact Or.inl ⟨ha1,hs⟩
  · have hpa : p.a=9 := ha.trans ha9
    have hz := route_nine_zero p hpa hj
    have hs : p.s=4 := by
      simpa only [hpa,hj,hz,Nat.reduceSub,Nat.reduceAdd,Nat.reduceDiv,
        Nat.reduceMod,Nat.add_zero] using p.s_eq
    exact Or.inr ⟨ha9,hs,hc0.symm.trans hz⟩

private theorem extended_one_image (b l : Nat) (hb : b≤18) (hl : l≤1) :
    evenTail [b,1,14,10,1,4] l 1 0=
      [1+(b+l)/10+b%10,6,6,2,5,5] := by
  have hp : (b+l)/10≤1 := by omega
  have hd : (1+(b+l)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (1+(b+l)/10)%10=1+(b+l)/10 := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem one_preceding_selection (b l n : Nat)
    (hb : b≤18) (hl : l≤1) (hn : n≤1)
    (hcarry : (1+(b+l)/10+b%10+n)/10=1) :
    b=8 ∨ b=9 ∨ b=17 ∨ b=18 := by
  by_cases hlo : b≤8
  · have hd : (b+l)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : b%10=b := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at hcarry
    exact Or.inl (by omega)
  · by_cases h9 : b=9
    · exact Or.inr (Or.inl h9)
    · have hd : (b+l)/10=1 := by omega
      have hm : b%10=b-10 := by omega
      rw [hd,hm] at hcarry
      have hs : b=17 ∨ b=18 := by omega
      exact Or.inr (Or.inr hs)


/-- One more original root cell is restricted by the actual first-row
prefix carry. The full prefix may include part of the retained bulk. -/
theorem returning_full_fourteen_ten_predecessor_pair
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (b a : Nat)
    (hroot : word 0++R 0=P++[b,a,14,10,1,4]) :
    (a=1 ∧ (b=8 ∨ b=9 ∨ b=17 ∨ b=18)) ∨ (a=9 ∧ b≤9) := by
  have hs0 : word 0++R 0=(P++[b])++[a,14,10,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  obtain ⟨P1,s,h1,hc1,hopts⟩ :=
    opening_prefix_rows k R hk h (P++[b]) a hs0
  rcases hopts with hone|hnine
  · obtain ⟨ha1,hs6⟩ := hone
    refine Or.inl ⟨ha1,?_⟩
    let X : Nat → List Nat := fun t => word t++R t
    let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
    have hW : OpeningWindows X C (fun _ => 9) :=
      existingSevenTailOpeningWindows k R hk h
    have h0 : X 0=P++[b,1,14,10,1,4] := by
      simpa only [ha1] using hroot
    have hb : b≤18 := hW.source_bounded 0 (by decide) b (by rw [h0]; simp)
    have hPb : bounded P := by
      intro z hz
      apply hW.source_bounded 0 (by decide) z
      rw [h0]
      exact List.mem_append_left _ hz
    let l := exitCarry P 1
    have hl : l≤1 := exit_bound P 1 (by decide) hPb
    let D := 1+(b+l)/10+b%10
    obtain ⟨V,hw0⟩ := even_window_split P [1,14,10,1,4] b 1 1 0 9
    have hVrow : X 1=V++[D,6,6,2,5] := by
      have hh := hw0.symm.trans (by simpa only [h0,Nat.zero_add] using hW.window0)
      change V++evenTail [b,1,14,10,1,4] l 1 0=X 1++[5] at hh
      rw [extended_one_image b l hb hl] at hh
      have ht : (V++[D,6,6,2,5])++[5]=X 1++[5] := by
        simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
      exact (List.append_cancel_right ht).symm
    have hP1row : X 1=P1++[6,6,2,5] := by
      simpa only [hs6] using h1
    have hP1 : P1=V++[D] := by
      have hh : P1++[6,6,2,5]=(V++[D])++[6,6,2,5] := by
        simpa only [List.append_assoc,List.singleton_append] using hP1row.symm.trans hVrow
      exact List.append_cancel_right hh
    have hVb : bounded V := by
      intro z hz
      apply hW.source_bounded 1 (by decide) z
      rw [hVrow]
      exact List.mem_append_left _ hz
    let n := exitCarry V 0
    have hn : n≤1 := exit_bound V 0 (by decide) hVb
    have hcarry : (1+(b+l)/10+b%10+n)/10=1 := by
      rw [hP1,exit_append] at hc1
      simpa only [exitCarry,D,n] using hc1
    exact one_preceding_selection b l n hb hl hn hcarry
  · obtain ⟨ha9,_,hzero⟩ := hnine
    refine Or.inr ⟨ha9,?_⟩
    rw [exit_append] at hzero
    simp only [exitCarry] at hzero
    omega

theorem returning_cap_fourteen_ten_predecessor_pair
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (b a : Nat)
    (hroot : R 0=P++[b,a,14,10,1,4]) :
    (a=1 ∧ (b=8 ∨ b=9 ∨ b=17 ∨ b=18)) ∨ (a=9 ∧ b≤9) := by
  apply returning_full_fourteen_ten_predecessor_pair k R hk h (word 0++P) b a
  simp only [hroot,List.append_assoc]

#print axioms returning_full_fourteen_ten_alphabet
#print axioms returning_cap_fourteen_ten_alphabet
#print axioms returning_full_fourteen_ten_predecessor_pair
#print axioms returning_cap_fourteen_ten_predecessor_pair
end NeutralNineCap.EightBulkFourteenTenAlphabet
