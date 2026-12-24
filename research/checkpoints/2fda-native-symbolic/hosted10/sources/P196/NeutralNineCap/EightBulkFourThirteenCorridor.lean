import P196.NeutralNineCap.EightBulkFiveTailCorridor

/-! Exact same-prefix opening corridors for fourth coefficients4,5,13,14.
The bit e distinguishes4/13 from5/14. Every complete physical window is
retained, including the phase5 exit border and the actual phase6 bound.
The earlier three APIs remain the e=0 projections. No returned family,
clock, finite table, or trajectory is replaced. -/
namespace NeutralNineCap.EightBulkFourThirteenCorridor
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixObstruction N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

structure Corridor (X : Nat → List Nat) (C : Nat → Nat) : Prop where
  route : ∃ P1 P2 P3 P4 P5 P6 : List Nat,
    X 1=P1++[5,2,5] ∧ X 2=P2++[10,4,10] ∧
    X 3=P3++[5,5] ∧ X 4=P4++[10,10] ∧
    X 5=P5++[2] ∧ X 6=P6++[4] ∧
    exitCarry P1 (C 1)=0 ∧ exitCarry P3 (C 3)=0 ∧
    exitCarry P5 (C 5)=0

structure CorridorAt (X : Nat → List Nat) (C : Nat → Nat) (e : Nat) : Prop where
  route : ∃ P1 P2 P3 P4 P5 P6 : List Nat,
    X 1=P1++[5+e,2,5] ∧ X 2=P2++[10+2*e,4,10] ∧
    X 3=P3++[5+2*e,5] ∧ X 4=P4++[10+4*e,10] ∧
    X 5=P5++[2+4*e] ∧ X 6=P6++[4+9*e] ∧
    exitCarry P1 (C 1)=0 ∧ exitCarry P3 (C 3)=0 ∧
    exitCarry P5 (C 5)=e

private theorem image0 (d e c : Nat) (he : e≤1)
    (hd : d=4+e ∨ d=13+e) (hc : c≤1) :
    evenTail [d,1,1,4] c 1 0=[5+e,2,5,5] := by
  rcases hd with rfl|rfl
  · have hq : (4+e+c)/10=0 := by omega
    have hm : (4+e)%10=4+e := Nat.mod_eq_of_lt (by omega)
    simp [evenTail,digits,exitCarry,hq,hm] <;> omega
  · have hq : (13+e+c)/10=1 := by omega
    have hm : (13+e)%10=3+e := by omega
    simp [evenTail,digits,exitCarry,hq,hm] <;> omega

private theorem image1 (e c : Nat) (he : e≤1) (hc : c≤1) :
    oddTail [5+e,2,5] c 5=[10+2*e+c,4,10,10] := by
  have hq : (5+e+c)/10=0 := by omega
  have hm : (5+e+c)%10=5+e+c := Nat.mod_eq_of_lt (by omega)
  have hp : (5+e)%10=5+e := Nat.mod_eq_of_lt (by omega)
  have hs : (5+e+c)+(5+e)=10+2*e+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hp,hs]

private theorem image2 (e c j : Nat) (he : e≤1) (hc : c≤1) (hj : j≤1) :
    evenTail [10+2*e+c,4,10] j 1 0=[5+2*e+c,5,2] := by
  have hq : (10+2*e+c+j)/10=1 := by omega
  have hm : (10+2*e+c)%10=2*e+c := by omega
  have hs : 5+(2*e+c)=5+2*e+c := by omega
  simp [evenTail,digits,exitCarry,hq,hm,hs]

private theorem image3 (p c : Nat) (hp : p≤8) (hc : c≤1) :
    oddTail [p,5] c 2=[2*p+c,10,4] := by
  have hq : (p+c)/10=0 := by omega
  have hm : (p+c)%10=p+c := Nat.mod_eq_of_lt (by omega)
  have hp0 : p%10=p := Nat.mod_eq_of_lt (by omega)
  have hs : p+c+p=2*p+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hp0,hs]

private theorem image4 (q c : Nat) (hqlo : 10≤q) (hqhi : q≤17)
    (hc : c≤1) :
    evenTail [q,10] c 0 4=[q-8,5] := by
  have hq : (q+c)/10=1 := by omega
  have hm : (q+1)%10=q-9 := by omega
  have hs : 1+(q-9)=q-8 := by omega
  simp [evenTail,digits,exitCarry,hq,hm,hs]

private theorem image5_raw (b c : Nat) (hb : b≤9) :
    oddTail [b] c 5=[(b+c)%10+b,10+(b+c)/10] := by
  have hb0 : b%10=b := Nat.mod_eq_of_lt (by omega)
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hb0]

private theorem image6 (a c : Nat) :
    evenTail [a] c 1 0=[(a+c)/10+(a+1)%10] := by
  simp [evenTail,digits,exitCarry]

private theorem phase_six_terminal_options (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (ht : (a+c)/10+(a+1)%10=5) : a=4 ∨ a=13 := by
  by_cases hlo : a≤8
  · have hq : (a+c)/10=0 := by omega
    have hm : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
    left
    omega
  · by_cases h9 : a=9
    · have hq : (a+c)/10≤1 := by omega
      have hm : (a+1)%10=0 := by omega
      omega
    · have hq : (a+c)/10=1 := by omega
      have hm : (a+1)%10=a-9 := by omega
      right
      omega

private theorem selected_odd_carries (e c1 c3 c5 : Nat)
    (he : e≤1) (h1 : c1≤1) (h3 : c3≤1) (h5 : c5≤1)
    (ha : 4+8*e+4*c1+2*c3+c5=4 ∨
      4+8*e+4*c1+2*c3+c5=13) :
    c1=0 ∧ c3=0 ∧ c5=e := by
  have he' : e=0 ∨ e=1 := by omega
  rcases he' with h0|h1e <;> rcases ha with ha4|ha13 <;> omega

/-- Seven complete opening windows select the actual odd-prefix carries.
The phase5 border is used before its normalized terminal is simplified. -/
theorem opening_remaining_fourth_corridor
    (X : Nat → List Nat) (C J : Nat → Nat)
    (hW : OpeningWindows X C J) (P : List Nat) (d e : Nat)
    (he : e≤1) (hd : d=4+e ∨ d=13+e)
    (hroot : X 0=P++[d,1,1,4]) : CorridorAt X C e := by
  have prefix_bound (t : Nat) (ht : t<7) (Q S : List Nat)
      (hX : X t=Q++S) : exitCarry Q (C t)≤1 :=
    exit_bound Q (C t) (hW.low_binary t ht) (by
      intro z hz
      apply hW.source_bounded t ht z
      rw [hX]
      exact List.mem_append_left S hz)
  let c0 := exitCarry P (C 0)
  have hc0 : c0≤1 := prefix_bound 0 (by decide) P [d,1,1,4] hroot
  have hw0 := hW.window0
  rw [hroot] at hw0
  obtain ⟨P1,hP1⟩ := even_window_split P [1,1,4] d (C 0) 1 0 (J 0)
  have h1 : X 1=P1++[5+e,2,5] := by
    have hh := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change P1++evenTail [d,1,1,4] c0 1 0=X 1++[5] at hh
    rw [image0 d e c0 he hd hc0] at hh
    have hx : (P1++[5+e,2,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hx).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := prefix_bound 1 (by decide) P1 [5+e,2,5] h1
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [5+e,2,5] (C 1) 5
  have h2 : X 2=P2++[10+2*e+c1,4,10] := by
    have hh := hP2.symm.trans hw1
    change P2++oddTail [5+e,2,5] c1 5=X 2++[10] at hh
    rw [image1 e c1 he hc1] at hh
    have hx : (P2++[10+2*e+c1,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hx).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound 2 (by decide) P2 [10+2*e+c1,4,10] h2
  let p := 5+2*e+c1
  have hp : p≤8 := by dsimp only [p]; omega
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [4,10] (10+2*e+c1) (C 2) 1 0 (J 2)
  have h3 : X 3=P3++[p,5] := by
    have hh := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [10+2*e+c1,4,10] c2 1 0=X 3++[2] at hh
    rw [image2 e c1 c2 he hc1 hc2] at hh
    have hx : (P3++[p,5])++[2]=X 3++[2] := by
      simpa only [p,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hx).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := prefix_bound 3 (by decide) P3 [p,5] h3
  let q := 2*p+c3
  have hqlo : 10≤q := by dsimp only [q,p]; omega
  have hqhi : q≤17 := by dsimp only [q,p]; omega
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P3 [p,5] (C 3) 2
  have h4 : X 4=P4++[q,10] := by
    have hh := hP4.symm.trans hw3
    change P4++oddTail [p,5] c3 2=X 4++[4] at hh
    rw [image3 p c3 hp hc3] at hh
    have hx : (P4++[q,10])++[4]=X 4++[4] := by
      simpa only [q,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hx).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound 4 (by decide) P4 [q,10] h4
  let b := q-8
  have hbhi : b≤9 := by dsimp only [b]; omega
  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [10] q (C 4) 0 4 (J 4)
  have h5 : X 5=P5++[b] := by
    have hh := hP5.symm.trans hw4
    change P5++evenTail [q,10] c4 0 4=X 5++[5] at hh
    rw [image4 q c4 hqlo hqhi hc4] at hh
    have hx : (P5++[b])++[5]=X 5++[5] := by
      simpa only [b,List.append_assoc,List.cons_append,List.nil_append] using hh
    exact (List.append_cancel_right hx).symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound 5 (by decide) P5 [b] h5
  have hw5 := hW.window5
  rw [h5] at hw5
  obtain ⟨P6,hP6⟩ := odd_window_split P5 [b] (C 5) 5
  have he5 : (P6++[(b+c5)%10+b])++[10+(b+c5)/10]=X 6++[10] := by
    have hh := hP6.symm.trans hw5
    change P6++oddTail [b] c5 5=X 6++[10] at hh
    rw [image5_raw b c5 hbhi] at hh
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using hh
  have ht5 : 10+(b+c5)/10=10 := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) he5
  have hdiv5 : (b+c5)/10=0 := by omega
  have hmod5 : (b+c5)%10=b+c5 := Nat.mod_eq_of_lt (by omega)
  let a := 2*b+c5
  have hsum5 : (b+c5)%10+b=a := by
    rw [hmod5]
    dsimp only [a]
    omega
  have h6 : X 6=P6++[a] := by
    have hx : (P6++[a])++[10]=X 6++[10] := by
      simpa only [hsum5,hdiv5,Nat.add_zero] using he5
    exact (List.append_cancel_right hx).symm
  have hahi : a≤18 := hW.source_bounded 6 (by decide) a (by
    rw [h6]
    simp)
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound 6 (by decide) P6 [a] h6
  have hw6 := hW.window6
  rw [h6] at hw6
  obtain ⟨P7,hP7⟩ := even_window_split P6 [] a (C 6) 1 0 (J 6)
  have he6 : P7++[(a+c6)/10+(a+1)%10]=X 7++[5] := by
    have hh := hP7.symm.trans (by simpa only [Nat.zero_add] using hw6)
    change P7++evenTail [a] c6 1 0=X 7++[5] at hh
    rw [image6 a c6] at hh
    exact hh
  have ht6 : (a+c6)/10+(a+1)%10=5 := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) he6
  have haopts : a=4 ∨ a=13 := phase_six_terminal_options a c6 hahi hc6 ht6
  have haexpand : a=4+8*e+4*c1+2*c3+c5 := by
    dsimp only [a,b,q,p]
    omega
  have hselected := selected_odd_carries e c1 c3 c5 he hc1 hc3 hc5 (by
    simpa only [haexpand] using haopts)
  obtain ⟨hc10,hc30,hc5e⟩ := hselected
  have hq : q=10+4*e := by dsimp only [q,p]; omega
  have hb : b=2+4*e := by dsimp only [b]; omega
  have ha : a=4+9*e := by dsimp only [a]; omega
  refine ⟨?_⟩
  refine ⟨P1,P2,P3,P4,P5,P6,h1,?_,?_,?_,?_,?_,hc10,hc30,hc5e⟩
  · simpa only [hc10,Nat.add_zero] using h2
  · simpa only [p,hc10,Nat.add_zero] using h3
  · simpa only [hq] using h4
  · simpa only [hb] using h5
  · simpa only [ha] using h6

/-- Full-word form for an unchanged positive304*k returned family. -/
theorem returning_full_remaining_fourth_corridor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (d e : Nat) (he : e≤1)
    (hd : d=4+e ∨ d=13+e)
    (hroot : word 0++R 0=P++[d,1,1,4]) :
    CorridorAt (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) e := by
  exact opening_remaining_fourth_corridor _ _ _
    (existingSevenTailOpeningWindows k R hk h) P d e he hd hroot

/-- The free-cap form keeps the complete physical collar in the prefix. -/
theorem returning_cap_remaining_fourth_corridor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (d e : Nat) (he : e≤1)
    (hd : d=4+e ∨ d=13+e)
    (hroot : R 0=P++[d,1,1,4]) :
    CorridorAt (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) e := by
  apply returning_full_remaining_fourth_corridor k R hk h (word 0++P) d e he hd
  simp only [hroot,List.append_assoc]

/-- The earlier4/13 interface is the e=0 projection of the common proof. -/
theorem opening_four_thirteen_corridor
    (X : Nat → List Nat) (C J : Nat → Nat)
    (hW : OpeningWindows X C J) (P : List Nat) (d : Nat)
    (hd : d=4 ∨ d=13) (hroot : X 0=P++[d,1,1,4]) :
    Corridor X C := by
  have hroute := opening_remaining_fourth_corridor X C J hW P d 0
    (by decide) hd hroot
  exact ⟨hroute.route⟩

theorem returning_full_four_thirteen_corridor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (d : Nat) (hd : d=4 ∨ d=13)
    (hroot : word 0++R 0=P++[d,1,1,4]) :
    Corridor (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) := by
  exact opening_four_thirteen_corridor _ _ _ (existingSevenTailOpeningWindows k R hk h)
    P d hd hroot

theorem returning_cap_four_thirteen_corridor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat) (d : Nat) (hd : d=4 ∨ d=13)
    (hroot : R 0=P++[d,1,1,4]) :
    Corridor (fun t => word t++R t) (fun t => if t%2=0 then 1 else 0) := by
  apply returning_full_four_thirteen_corridor k R hk h (word 0++P) d hd
  simp only [hroot,List.append_assoc]

#print axioms opening_remaining_fourth_corridor
#print axioms returning_full_remaining_fourth_corridor
#print axioms returning_cap_remaining_fourth_corridor
#print axioms opening_four_thirteen_corridor
#print axioms returning_full_four_thirteen_corridor
#print axioms returning_cap_four_thirteen_corridor
end NeutralNineCap.EightBulkFourThirteenCorridor
