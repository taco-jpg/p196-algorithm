import Lean.PrivateName
import P196.NeutralNineCap.EightBulkTenCorridorTransport
import P196.NeutralNineCap.EightBulkFourThirteenNonzero
import P196.NeutralNineCap.EightBulkNineThirteenTail

/-! Necessary predecessor and same-prefix carry restrictions for the
actual third-ten root [a,13,10,1,4]. Only the already-proved complete
OpeningWindows transport uses an auxiliary row0. No changed returned
family is introduced. Existing scalar inversions and the actual first
crop are reused. -/
namespace NeutralNineCap.EightBulkThirteenTenOpening
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkTenCorridorTransport
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

macro "existingThirteenTenOpeningImage0" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image0))

macro "existingThirteenTenOpeningImage1" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image1))

macro "existingThirteenTenOpeningImage2" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image2))

macro "existingThirteenTenOpeningImage3" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image3))

macro "existingThirteenTenOpeningImage4" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image4))

macro "existingThirteenTenOpeningImage5" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image5))

macro "existingThirteenTenOpeningImage6" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenPredecessors
    `NeutralNineCap.EightBulkFourThirteenPredecessors.image6))

macro "existingThirteenTenOpeningZero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkFourThirteenNonzero
    `NeutralNineCap.EightBulkFourThirteenNonzero.route_zero_forces_one))

macro "existingThirteenTenOpeningNineExits" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkNineThirteenTail
    `NeutralNineCap.EightBulkNineThirteenTail.nine_route_exits))

macro "existingThirteenTenOpeningNineWindow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkNineThirteenTail
    `NeutralNineCap.EightBulkNineThirteenTail.nine_thirteen_window))

/-- The auxiliary row0 is used only by the complete-window transport.
All displayed later rows and prefix carries belong to the original
positive whole-clock returned family. -/
theorem returning_full_thirteen_ten_route (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hactual : word 0++R 0=P++[a,13,10,1,4]) :
    ∃ p : EightBulkFourThirteenArithmetic.Route,
      p.a=a ∧ p.j=1 ∧ p.c0=exitCarry P 1 ∧
      ∃ P1 P3 P4 P5 P7 : List Nat,
        word 1++R 1=P1++[p.s,5,2,5] ∧ exitCarry P1 0=p.c1 ∧
        word 3++R 3=P3++[p.b,5,5] ∧ exitCarry P3 0=p.c3 ∧
        word 4++R 4=P4++[p.v,10,10] ∧
        word 5++R 5=P5++[p.w,2] ∧ exitCarry P5 0=p.c5 ∧
        word 7++R 7=P7++[p.g] ∧ exitCarry P7 (lowInAt 0 7)=p.c7 := by
  let A : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hA : OpeningWindows A C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hactual13 : A 0=(P++[a])++[13,10,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hactual
  let X : Nat → List Nat := fun t =>
    if t=0 then P++[a,13,1,1,4] else A t
  have hW : OpeningWindows X C (fun _ => 9) := by
    have ht := tenCorridorOpeningTransport A C (fun _ => 9) hA
      (P++[a]) 13 (by decide) hactual13
    simpa only [X,List.append_assoc,List.singleton_append] using ht
  let j : Nat := 1
  have hj : j≤1 := by decide
  have hroot : X 0=P++[a,4+9*j,1,1,4] := rfl
  have bound (t : Nat) (ht : t<7) (Q S : List Nat)
      (hX : X t=Q++S) : exitCarry Q (C t)≤1 :=
    exit_bound Q (C t) (hW.low_binary t ht) (by
      intro z hz
      apply hW.source_bounded t ht z
      rw [hX]
      exact List.mem_append_left S hz)
  have hs0 : X 0=(P++[a])++[4+9*j,1,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hd : 4+9*j=4+0 ∨ 4+9*j=13+0 := by omega
  have hr := EightBulkFourThirteenCorridor.opening_remaining_fourth_corridor
    X C (fun _ => 9) hW (P++[a]) (4+9*j) 0 (by decide) hd hs0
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
    rw [existingThirteenTenOpeningImage0 a j c0 ha hj hc0] at he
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
    rw [existingThirteenTenOpeningImage1 s c1 hs hz1] at he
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
    rw [existingThirteenTenOpeningImage2 t c2 ht hc2] at he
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
    rw [existingThirteenTenOpeningImage3 b c3 hb hz3] at he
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
    rw [existingThirteenTenOpeningImage4 v c4 hv hc4] at he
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
    rw [existingThirteenTenOpeningImage5 w c5 hz5] at he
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
    rw [existingThirteenTenOpeningImage6 f c6 hf hc6] at he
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
  exact ⟨p,rfl,rfl,rfl,P1,P3,P4,P5,P7,h1,rfl,h3,rfl,h4,h5,rfl,h7row,rfl⟩

private theorem route_nine_exits (p : EightBulkFourThirteenArithmetic.Route)
    (ha : p.a=9) (hj : p.j=1)
    (hw : p.w=0 ∨ p.w=5 ∨ p.w=6) :
    p.c0=0 ∧ p.c1=0 ∧ p.s=3 := by
  have hc0 := p.c0_le
  have hq : (p.a+p.c0)/10=p.c0 := by rw [ha]; omega
  have hm : (p.a+p.j)%10=0 := by rw [ha,hj] <;> rfl
  have hs : p.s=3+p.c0 := by
    have he := p.s_eq
    rw [hq,hm,hj] at he
    omega
  have hc := existingThirteenTenOpeningNineExits
    p.c0 p.c1 p.c2 p.c3 p.c4 p.s p.t p.b p.v p.w
    p.c0_le p.c1_le p.c2_le p.c3_le p.c4_le p.v_le
    hs p.t_eq p.b_eq p.v_eq p.w_eq hw
  exact ⟨hc.1,hc.2,by omega⟩

/-- Six necessary root predecessors remain. The phase5 and phase7
alternatives preserve the same actual prefixes and their actual exits. -/
theorem returning_full_thirteen_ten_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : word 0++R 0=P++[a,13,10,1,4]) :
    (a=1 ∨ a=2 ∨ a=3 ∨ a=10 ∨ a=11 ∨ a=12) ∧
    ∃ P5 w, word 5++R 5=P5++[w,2] ∧
      ((w=0 ∧ exitCarry P5 0=1) ∨
       (w=5 ∧ exitCarry P5 0=0) ∨ (w=6 ∧ exitCarry P5 0=0)) ∧
      ∃ P7 g, word 7++R 7=P7++[g] ∧
        exitCarry P7 (lowInAt 0 7)=0 ∧ (g=5 ∨ g=7) := by
  obtain ⟨p,hpa,hpj,hpc0,P1,_,P4,P5,P7,h1,hc1,_,_,h4,h5,hc5,h7,hc7⟩ :=
    returning_full_thirteen_ten_route k R hk h P a hroot
  have ho := EightBulkFourThirteenArithmetic.route_options p
  have h4short : word 4++R 4=(P4++[p.v])++[10,10] := by
    simpa only [List.append_assoc,List.singleton_append] using h4
  have hopts :
      (p.w=0 ∧ p.c5=1) ∨ (p.w=5 ∧ p.c5=0) ∨ (p.w=6 ∧ p.c5=0) := by
    rcases ho.2.1 with o0|o1|o5|o6
    · exact Or.inl o0
    · have h5one : word 5++R 5=P5++[1,2] := by
        simpa only [o1.1] using h5
      exact False.elim
        (EightBulkFourThirteenOneTwo.returning_phase5_one_two_impossible
          k R hk h (P4++[p.v]) P5 h4short h5one (hc5.trans o1.2))
    · exact Or.inr (Or.inl o5)
    · exact Or.inr (Or.inr o6)
  have hwopts : p.w=0 ∨ p.w=5 ∨ p.w=6 := by
    rcases hopts with o0|o5|o6
    · exact Or.inl o0.1
    · exact Or.inr (Or.inl o5.1)
    · exact Or.inr (Or.inr o6.1)
  have hne0 : a≠0 := by
    intro ha0
    have hw1 := existingThirteenTenOpeningZero p (hpa.trans ha0)
    rcases hwopts with hw0|hw5|hw6 <;> omega
  have hne9 : a≠9 := by
    intro ha9
    obtain ⟨hpc00,hpc10,hps3⟩ := route_nine_exits p (hpa.trans ha9) hpj hwopts
    have hPzero : exitCarry P 1=0 := hpc0.symm.trans hpc00
    have hP1zero : exitCarry P1 0=0 := hc1.trans hpc10
    have hrow1 : word 1++R 1=P1++[3,5,2,5] := by
      simpa only [hps3] using h1
    let A : Nat → List Nat := fun t => word t++R t
    let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
    have hA : OpeningWindows A C (fun _ => 9) :=
      existingSevenTailOpeningWindows k R hk h
    have hs0 : A 0=(P++[9])++[13,10,1,4] := by
      simpa only [ha9,List.append_assoc,List.singleton_append] using hroot
    let Y : Nat → List Nat := fun t =>
      if t=0 then P++[9,13,1,1,4] else A t
    have hY : OpeningWindows Y C (fun _ => 9) := by
      have ht := tenCorridorOpeningTransport A C (fun _ => 9) hA
        (P++[9]) 13 (by decide) hs0
      simpa only [Y,List.append_assoc,List.singleton_append] using ht
    have hy0 : Y 0=P++[9,13,1,1,4] := rfl
    have he := hY.window0
    rw [hy0] at he
    have he' :
        window (P++[9,13,1,1,4]) 1 1
          [exitCarry (P++[9,13,1,1,4]) 1] [9] [] =
        (word 1++R 1)++[5] := by
      simpa only [Nat.zero_add] using he
    rw [existingThirteenTenOpeningNineWindow P hPzero] at he'
    change window P 1 1 [9] [9] []++[3,5,2,5,5]=(word 1++R 1)++[5] at he'
    have hh : (window P 1 1 [9] [9] []++[3,5,2,5])++[5]=
        (word 1++R 1)++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he'
    have hsame : window P 1 1 [9] [9] []=P1 := by
      exact List.append_cancel_right ((List.append_cancel_right hh).trans hrow1)
    have hPb : bounded P := by
      intro z hz
      apply hA.source_bounded 0 (by decide) z
      rw [show A 0=P++[a,13,10,1,4] from hroot]
      exact List.mem_append_left [a,13,10,1,4] hz
    have hWb : bounded (window P 1 1 [9] [9] []) := by
      rw [hsame]
      intro z hz
      apply hA.source_bounded 1 (by decide) z
      rw [show A 1=P1++[3,5,2,5] from hrow1]
      exact List.mem_append_left [3,5,2,5] hz
    have h1one := EightBulkNineThirteenTail.neutral_prefix_window_exit_one P hPb hPzero hWb
    rw [hsame] at h1one
    omega
  have haopts : a=1 ∨ a=2 ∨ a=3 ∨ a=10 ∨ a=11 ∨ a=12 := by
    have ha := ho.1
    rw [hpa] at ha
    rcases ha with hlo|hhi|h9 <;> omega
  have hg : p.g=5 ∨ p.g=7 := by
    have hc := ho.2.2
    rcases p.crop with h0|h2|h5|h7 <;> omega
  refine ⟨haopts,P5,p.w,h5,?_,P7,p.g,h7,hc7.trans ho.2.2,hg⟩
  simpa only [hc5] using hopts

/-- The free cap retains the complete original eight-cell collar. -/
theorem returning_cap_thirteen_ten_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (a : Nat)
    (hroot : R 0=P++[a,13,10,1,4]) :
    (a=1 ∨ a=2 ∨ a=3 ∨ a=10 ∨ a=11 ∨ a=12) ∧
    ∃ P5 w, word 5++R 5=P5++[w,2] ∧
      ((w=0 ∧ exitCarry P5 0=1) ∨
       (w=5 ∧ exitCarry P5 0=0) ∨ (w=6 ∧ exitCarry P5 0=0)) ∧
      ∃ P7 g, word 7++R 7=P7++[g] ∧
        exitCarry P7 (lowInAt 0 7)=0 ∧ (g=5 ∨ g=7) := by
  apply returning_full_thirteen_ten_options k R hk h (word 0++P) a
  simp only [hroot,List.append_assoc]

#print axioms returning_full_thirteen_ten_route
#print axioms returning_full_thirteen_ten_options
#print axioms returning_cap_thirteen_ten_options
end NeutralNineCap.EightBulkThirteenTenOpening
