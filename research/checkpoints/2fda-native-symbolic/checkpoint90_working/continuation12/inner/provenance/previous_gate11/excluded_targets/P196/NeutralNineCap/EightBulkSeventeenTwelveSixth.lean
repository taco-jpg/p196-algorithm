import P196.NeutralNineCap.EightBulkSeventeenTwelveOpening
import P196.NeutralNineCap.EightBulkSeventeenTwelveSixthClosing

/-! The original sixth coefficient is constrained by both closing windows
and the same original opening prefixes. The phase3 reset and the longer
phase5 row are retained for subsequent actual-clock arguments. -/
namespace NeutralNineCap.EightBulkSeventeenTwelveSixth
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkSeventeenTwelveSixthArithmetic
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def OpeningProfile (X : Nat → List Nat) (C : Nat → Nat) : Prop :=
  ∃ P1 P2 P3 P4 P5 D E F G H,
    X 1=P1++[D,9,11,4,5] ∧ exitCarry (P1++[D]) (C 1)=0 ∧
    X 2=P2++[E,9,2,9,10] ∧ exitCarry (P2++[E]) (C 2)=1 ∧
    X 3=P3++[F,12,12,0] ∧ exitCarry (P3++[F]) (C 3)=0 ∧
    X 4=P4++[G,5,5,1] ∧
    X 5=P5++[H,10,6] ∧ exitCarry (P5++[H]) (C 5)=1 ∧
    9≤H ∧ H≤15

private theorem image0 (v c : Nat) (hv : v≤18) (hc : c≤1) :
    evenTail [v,10,17,12,1,4] c 1 0=
      [(v+c)/10+(v+1)%10,9,11,4,5,5] := by
  have hq : (v+c)/10≤1 := by omega
  have hd : (10+(v+c)/10)/10=1 := by omega
  have hm : (10+(v+c)/10)%10=(v+c)/10 := by omega
  simp [evenTail,digits,exitCarry,hd,hm]

private theorem image1 (D c : Nat) (hq : (D+c)/10=0) :
    oddTail [D,9,11,4,5] c 5=
      [(D+c)%10+(D+1)%10,9,2,9,10,10] := by
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq]

private theorem image2 (E c : Nat) (hq : (E+c)/10=1) :
    evenTail [E,9,2,9,10] c 1 0=[E%10,12,12,0,2] := by
  simp [evenTail,digits,exitCarry,hq]

private theorem image3 (F c : Nat) (hF : F≤18) (hc : c≤1) :
    oddTail [F,12,12,0] c 2=
      [(F+c)%10+(F+1)%10,5+(F+c)/10,5,1,4] := by
  have hq : (F+c)/10≤1 := by omega
  have hd : (12+(F+c)/10)/10=1 := by omega
  have hm : (12+(F+c)/10)%10=2+(F+c)/10 := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hd,hm] <;> omega

private theorem image4 (G b c : Nat) (hG : G≤18) (hb : b≤1) (hc : c≤1) :
    evenTail [G,5+b,5,1] c 0 4=
      [5+b+(G+c)/10+G%10,10+b,6,5] := by
  have hq : (G+c)/10≤1 := by omega
  have hd : (5+b+(G+c)/10)/10=0 := Nat.div_eq_of_lt (by omega)
  have hm : (5+b+(G+c)/10)%10=5+b+(G+c)/10 := Nat.mod_eq_of_lt (by omega)
  have hbq : (5+b)/10=0 := Nat.div_eq_of_lt (by omega)
  have hbm : (5+b)%10=5+b := Nat.mod_eq_of_lt (by omega)
  simp [evenTail,digits,exitCarry,hd,hm,hbq,hbm] <;> omega

private theorem original_opening_profile
    (X : Nat → List Nat) (C J : Nat → Nat) (h : OpeningWindows X C J)
    (P0 : List Nat) (v : Nat) (hroot : X 0=P0++[v,10,17,12,1,4])
    (hshort : EightBulkTwelveOnePrefixProfile.PrefixProfile X C 17)
    (hlater : EightBulkSeventeenTwelveOpening.CarryProfile X C) :
    ((3≤v ∧ v≤8) ∨ (12≤v ∧ v≤17)) ∧ OpeningProfile X C := by
  obtain ⟨Q1,hQ1,hQ1carry⟩ : ∃ Q1,
      X 1=Q1++[11,4,5] ∧ exitCarry Q1 (C 1)=0 := by
    unfold EightBulkTwelveOnePrefixProfile.PrefixProfile at hshort
    rcases hshort with ⟨hf,_⟩|⟨_,Q1,_,h1,hc1,_,_⟩|⟨hf,_⟩
    · omega
    · exact ⟨Q1,h1,hc1⟩
    · omega
  obtain ⟨Q2,Q5,G2,W5,hQ2,hQ2carry,hQ5,hQ5carry⟩ := hlater
  have hv : v≤18 := h.source_bounded 0 (by decide) v (by rw [hroot]; simp)
  let c0 := exitCarry P0 (C 0)
  have hc0 : c0≤1 := exit_bound P0 (C 0) (h.low_binary 0 (by decide)) (by
    intro z hz
    apply h.source_bounded 0 (by decide) z
    rw [hroot]
    exact List.mem_append_left _ hz)
  let D := (v+c0)/10+(v+1)%10
  obtain ⟨P1,hw0⟩ := even_window_split P0 [10,17,12,1,4] v (C 0) 1 0 (J 0)
  have h1 : X 1=P1++[D,9,11,4,5] := by
    have hh := hw0.symm.trans (by simpa only [hroot,Nat.zero_add] using h.window0)
    change P1++evenTail [v,10,17,12,1,4] c0 1 0=X 1++[5] at hh
    rw [image0 v c0 hv hc0] at hh
    have hh' : (P1++[D,9,11,4,5])++[5]=X 1++[5] := by
      simpa only [D,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hD : D≤18 := h.source_bounded 1 (by decide) D (by rw [h1]; simp)
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := exit_bound P1 (C 1) (h.low_binary 1 (by decide)) (by
    intro z hz
    apply h.source_bounded 1 (by decide) z
    rw [h1]
    exact List.mem_append_left _ hz)
  have hQ1eq : Q1=P1++[D,9] := by
    have hh : Q1++[11,4,5]=(P1++[D,9])++[11,4,5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hQ1.symm.trans h1
    exact List.append_cancel_right hh
  have hcarry1 : (D+c1)/10=0 := by
    have hq : (D+c1)/10≤1 := by omega
    rw [hQ1eq,exit_append] at hQ1carry
    have hh : (9+(D+c1)/10)/10=0 := hQ1carry
    omega
  let E := (D+c1)%10+(D+1)%10
  obtain ⟨P2,hw1⟩ := odd_window_split P1 [D,9,11,4,5] (C 1) 5
  have h2 : X 2=P2++[E,9,2,9,10] := by
    have hh := hw1.symm.trans (by simpa only [h1] using h.window1)
    change P2++oddTail [D,9,11,4,5] c1 5=X 2++[10] at hh
    rw [image1 D c1 hcarry1] at hh
    have hh' : (P2++[E,9,2,9,10])++[10]=X 2++[10] := by
      simpa only [E,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := exit_bound P2 (C 2) (h.low_binary 2 (by decide)) (by
    intro z hz
    apply h.source_bounded 2 (by decide) z
    rw [h2]
    exact List.mem_append_left _ hz)
  have hQ2eq : Q2=P2++[E] := by
    have hh : (Q2++[G2])++[2,9,10]=((P2++[E])++[9])++[2,9,10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hQ2.symm.trans h2
    have hp := List.append_cancel_right hh
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hp
    have hG2 : G2=9 := by simpa only [List.getLastD_concat] using hlast
    rw [hG2] at hp
    exact List.append_cancel_right hp
  have hcarry2 : (E+c2)/10=1 := by
    rw [hQ2eq,exit_append] at hQ2carry
    exact hQ2carry
  let F := E%10
  obtain ⟨P3,hw2⟩ := even_window_split P2 [9,2,9,10] E (C 2) 1 0 (J 2)
  have h3 : X 3=P3++[F,12,12,0] := by
    have hh := hw2.symm.trans (by simpa only [h2,Nat.zero_add] using h.window2)
    change P3++evenTail [E,9,2,9,10] c2 1 0=X 3++[2] at hh
    rw [image2 E c2 hcarry2] at hh
    have hh' : (P3++[F,12,12,0])++[2]=X 3++[2] := by
      simpa only [F,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hF : F≤18 := h.source_bounded 3 (by decide) F (by rw [h3]; simp)
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := exit_bound P3 (C 3) (h.low_binary 3 (by decide)) (by
    intro z hz
    apply h.source_bounded 3 (by decide) z
    rw [h3]
    exact List.mem_append_left _ hz)
  let b := (F+c3)/10
  have hb : b≤1 := by dsimp only [b]; omega
  let G := (F+c3)%10+(F+1)%10
  obtain ⟨P4,hw3⟩ := odd_window_split P3 [F,12,12,0] (C 3) 2
  have h4 : X 4=P4++[G,5+b,5,1] := by
    have hh := hw3.symm.trans (by simpa only [h3] using h.window3)
    change P4++oddTail [F,12,12,0] c3 2=X 4++[4] at hh
    rw [image3 F c3 hF hc3] at hh
    have hh' : (P4++[G,5+b,5,1])++[4]=X 4++[4] := by
      simpa only [G,b,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  have hG : G≤18 := h.source_bounded 4 (by decide) G (by rw [h4]; simp)
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := exit_bound P4 (C 4) (h.low_binary 4 (by decide)) (by
    intro z hz
    apply h.source_bounded 4 (by decide) z
    rw [h4]
    exact List.mem_append_left _ hz)
  let H := 5+b+(G+c4)/10+G%10
  obtain ⟨P5,hw4⟩ := even_window_split P4 [5+b,5,1] G (C 4) 0 4 (J 4)
  have h5 : X 5=P5++[H,10+b,6] := by
    have hh := hw4.symm.trans (by simpa only [h4] using h.window4)
    change P5++evenTail [G,5+b,5,1] c4 0 4=X 5++[5] at hh
    rw [image4 G b c4 hG hb hc4] at hh
    have hh' : (P5++[H,10+b,6])++[5]=X 5++[5] := by
      simpa only [H,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hh').symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := exit_bound P5 (C 5) (h.low_binary 5 (by decide)) (by
    intro z hz
    apply h.source_bounded 5 (by decide) z
    rw [h5]
    exact List.mem_append_left _ hz)
  have hQ5eq : Q5=P5++[H] := by
    have hh : (Q5++[W5])++[6]=((P5++[H])++[10+b])++[6] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hQ5.symm.trans h5
    have hp := List.append_cancel_right hh
    have hlast := congrArg (fun L : List Nat => L.getLastD 0) hp
    have hW5 : W5=10+b := by simpa only [List.getLastD_concat] using hlast
    rw [hW5] at hp
    exact List.append_cancel_right hp
  have hcarry5 : (H+c5)/10=1 := by
    rw [hQ5eq,exit_append] at hQ5carry
    exact hQ5carry
  obtain ⟨hvopt,hb0,hH9,hH15⟩ := opening_sixth_selection
    v c0 c1 c2 c3 c4 c5 D E F G b H hv
      hc0 hc1 hc2 hc3 hc4 hc5 hG rfl rfl rfl rfl rfl rfl
      hcarry1 hcarry2 hcarry5
  have h4' : X 4=P4++[G,5,5,1] := by
    simpa only [hb0,Nat.add_zero] using h4
  have h5' : X 5=P5++[H,10,6] := by
    simpa only [hb0,Nat.add_zero] using h5
  refine ⟨hvopt,P1,P2,P3,P4,P5,D,E,F,G,H,h1,?_,h2,?_,h3,?_,h4',h5',?_,hH9,hH15⟩
  · rw [exit_append]
    exact hcarry1
  · rw [exit_append]
    exact hcarry2
  · rw [exit_append]
    exact hb0
  · rw [exit_append]
    exact hcarry5

/-- The genuine sixth coefficient lies in two short intervals. The
conclusion keeps its actual opening and final-pair witnesses. -/
theorem returning_full_seventeen_twelve_sixth_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (v : Nat)
    (hroot : word 0++R 0=P0++[v,10,17,12,1,4]) :
    ((4≤v ∧ v≤8) ∨ (12≤v ∧ v≤17)) ∧
    OpeningProfile (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) ∧
    EightBulkSeventeenTwelveSixthClosing.ClosingProfile k R v := by
  have hroot5 : word 0++R 0=(P0++[v])++[10,17,12,1,4] := by
    simpa only [List.append_assoc,List.singleton_append] using hroot
  have hlater :=
    (EightBulkSeventeenTwelveOpening.returning_full_seventeen_twelve_predecessor_ten
      k R hk h (P0++[v]) 10 hroot5).2
  have hroot4 : word 0++R 0=(P0++[v,10])++[17,12,1,4] := by
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hroot
  have hshort := EightBulkTwelveOnePrefixProfile.returning_full_twelve_one_prefix_profile
    k R hk h (P0++[v,10]) 17 hroot4
  obtain ⟨hvo,hprofile⟩ := original_opening_profile _ _ _
    (existingClosingOpeningWindows k R hk h) P0 v hroot hshort hlater
  obtain ⟨hv4,hclosing⟩ :=
    EightBulkSeventeenTwelveSixthClosing.returning_full_seventeen_twelve_sixth_closing
      k R hk h P0 v hroot
  refine ⟨?_,hprofile,hclosing⟩
  rcases hvo with ⟨_,hv8⟩|hvhigh
  · exact Or.inl ⟨hv4,hv8⟩
  · exact Or.inr hvhigh

theorem returning_cap_seventeen_twelve_sixth_options
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P0 : List Nat) (v : Nat) (hroot : R 0=P0++[v,10,17,12,1,4]) :
    ((4≤v ∧ v≤8) ∨ (12≤v ∧ v≤17)) ∧
    OpeningProfile (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) ∧
    EightBulkSeventeenTwelveSixthClosing.ClosingProfile k R v := by
  apply returning_full_seventeen_twelve_sixth_options k R hk h (word 0++P0) v
  simp only [hroot,List.append_assoc]

#print axioms returning_full_seventeen_twelve_sixth_options
#print axioms returning_cap_seventeen_twelve_sixth_options
end NeutralNineCap.EightBulkSeventeenTwelveSixth
