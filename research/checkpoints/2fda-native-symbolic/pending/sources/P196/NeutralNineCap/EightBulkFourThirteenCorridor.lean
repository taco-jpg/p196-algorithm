import P196.NeutralNineCap.EightBulkFiveTailCorridor

/-! Exact same-prefix opening corridor for fourth coefficients4 and13.
Every complete window is retained. No returned family or clock is replaced. -/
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

private theorem image0 (d c : Nat) (hd : d=4 ∨ d=13) (hc : c≤1) :
    evenTail [d,1,1,4] c 1 0=[5,2,5,5] := by
  rcases hd with rfl|rfl
  · have hq : (4+c)/10=0 := by omega
    simp [evenTail,digits,exitCarry,hq]
  · have hq : (13+c)/10=1 := by omega
    simp [evenTail,digits,exitCarry,hq]

private theorem image1 (c : Nat) (hc : c≤1) :
    oddTail [5,2,5] c 5=[10+c,4,10,10] := by
  have hq : (5+c)/10=0 := by omega
  have hm : (5+c)%10=5+c := Nat.mod_eq_of_lt (by omega)
  have hs : 5+c+5=10+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hs]

private theorem image2 (c e : Nat) (hc : c≤1) (he : e≤1) :
    evenTail [10+c,4,10] e 1 0=[5+c,5,2] := by
  have hq : (10+c+e)/10=1 := by omega
  have hm : (10+c)%10=c := by omega
  simp [evenTail,digits,exitCarry,hq,hm]

private theorem image3 (p c : Nat) (hp : p≤6) (hc : c≤1) :
    oddTail [p,5] c 2=[2*p+c,10,4] := by
  have hq : (p+c)/10=0 := by omega
  have hm : (p+c)%10=p+c := Nat.mod_eq_of_lt (by omega)
  have hp0 : p%10=p := Nat.mod_eq_of_lt (by omega)
  have hs : p+c+p=2*p+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hp0,hs]

private theorem image4 (q c : Nat) (hqlo : 10≤q) (hqhi : q≤13)
    (hc : c≤1) :
    evenTail [q,10] c 0 4=[q-8,5] := by
  have hq : (q+c)/10=1 := by omega
  have hm : (q+1)%10=q-9 := by omega
  have hs : 1+(q-9)=q-8 := by omega
  simp [evenTail,digits,exitCarry,hq,hm,hs]

private theorem image5 (b c : Nat) (hb : b≤5) (hc : c≤1) :
    oddTail [b] c 5=[2*b+c,10] := by
  have hq : (b+c)/10=0 := by omega
  have hm : (b+c)%10=b+c := Nat.mod_eq_of_lt (by omega)
  have hb0 : b%10=b := Nat.mod_eq_of_lt (by omega)
  have hs : b+c+b=2*b+c := by omega
  simp [oddTail,NeutralRunInverse.aligned,digits,exitCarry,hq,hm,hb0,hs]

private theorem image6 (a c : Nat) :
    evenTail [a] c 1 0=[(a+c)/10+(a+1)%10] := by
  simp [evenTail,digits,exitCarry]

/-- The actual phase6 border forces the three earlier odd-prefix carries
to zero. Even-prefix carries remain the normalization bits of their rows. -/
theorem opening_four_thirteen_corridor
    (X : Nat → List Nat) (C J : Nat → Nat)
    (hW : OpeningWindows X C J) (P : List Nat) (d : Nat)
    (hd : d=4 ∨ d=13) (hroot : X 0=P++[d,1,1,4]) :
    Corridor X C := by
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
  have h1 : X 1=P1++[5,2,5] := by
    have he := hP1.symm.trans (by simpa only [Nat.zero_add] using hw0)
    change P1++evenTail [d,1,1,4] c0 1 0=X 1++[5] at he
    rw [image0 d c0 hd hc0] at he
    have hh : (P1++[5,2,5])++[5]=X 1++[5] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c1 := exitCarry P1 (C 1)
  have hc1 : c1≤1 := prefix_bound 1 (by decide) P1 [5,2,5] h1
  have hw1 := hW.window1
  rw [h1] at hw1
  obtain ⟨P2,hP2⟩ := odd_window_split P1 [5,2,5] (C 1) 5
  have h2 : X 2=P2++[10+c1,4,10] := by
    have he := hP2.symm.trans hw1
    change P2++oddTail [5,2,5] c1 5=X 2++[10] at he
    rw [image1 c1 hc1] at he
    have hh : (P2++[10+c1,4,10])++[10]=X 2++[10] := by
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c2 := exitCarry P2 (C 2)
  have hc2 : c2≤1 := prefix_bound 2 (by decide) P2 [10+c1,4,10] h2
  let p := 5+c1
  have hp : p≤6 := by omega
  have hw2 := hW.window2
  rw [h2] at hw2
  obtain ⟨P3,hP3⟩ := even_window_split P2 [4,10] (10+c1) (C 2) 1 0 (J 2)
  have h3 : X 3=P3++[p,5] := by
    have he := hP3.symm.trans (by simpa only [Nat.zero_add] using hw2)
    change P3++evenTail [10+c1,4,10] c2 1 0=X 3++[2] at he
    rw [image2 c1 c2 hc1 hc2] at he
    have hh : (P3++[p,5])++[2]=X 3++[2] := by
      simpa only [p,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c3 := exitCarry P3 (C 3)
  have hc3 : c3≤1 := prefix_bound 3 (by decide) P3 [p,5] h3
  let q := 2*p+c3
  have hqlo : 10≤q := by dsimp only [q,p]; omega
  have hqhi : q≤13 := by omega
  have hw3 := hW.window3
  rw [h3] at hw3
  obtain ⟨P4,hP4⟩ := odd_window_split P3 [p,5] (C 3) 2
  have h4 : X 4=P4++[q,10] := by
    have he := hP4.symm.trans hw3
    change P4++oddTail [p,5] c3 2=X 4++[4] at he
    rw [image3 p c3 hp hc3] at he
    have hh : (P4++[q,10])++[4]=X 4++[4] := by
      simpa only [q,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c4 := exitCarry P4 (C 4)
  have hc4 : c4≤1 := prefix_bound 4 (by decide) P4 [q,10] h4
  let b := q-8
  have hblo : 2≤b := by omega
  have hbhi : b≤5 := by omega
  have hw4 := hW.window4
  rw [h4] at hw4
  obtain ⟨P5,hP5⟩ := even_window_split P4 [10] q (C 4) 0 4 (J 4)
  have h5 : X 5=P5++[b] := by
    have he := hP5.symm.trans hw4
    change P5++evenTail [q,10] c4 0 4=X 5++[5] at he
    rw [image4 q c4 hqlo hqhi hc4] at he
    have hh : (P5++[b])++[5]=X 5++[5] := by
      simpa only [b,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c5 := exitCarry P5 (C 5)
  have hc5 : c5≤1 := prefix_bound 5 (by decide) P5 [b] h5
  let a := 2*b+c5
  have halo : 4≤a := by omega
  have hahi : a≤11 := by omega
  have hw5 := hW.window5
  rw [h5] at hw5
  obtain ⟨P6,hP6⟩ := odd_window_split P5 [b] (C 5) 5
  have h6 : X 6=P6++[a] := by
    have he := hP6.symm.trans hw5
    change P6++oddTail [b] c5 5=X 6++[10] at he
    rw [image5 b c5 hbhi hc5] at he
    have hh : (P6++[a])++[10]=X 6++[10] := by
      simpa only [a,List.append_assoc,List.cons_append,List.nil_append] using he
    exact (List.append_cancel_right hh).symm
  let c6 := exitCarry P6 (C 6)
  have hc6 : c6≤1 := prefix_bound 6 (by decide) P6 [a] h6
  have hw6 := hW.window6
  rw [h6] at hw6
  obtain ⟨P7,hP7⟩ := even_window_split P6 [] a (C 6) 1 0 (J 6)
  have he6 : P7++[(a+c6)/10+(a+1)%10]=X 7++[5] := by
    have he := hP7.symm.trans (by simpa only [Nat.zero_add] using hw6)
    change P7++evenTail [a] c6 1 0=X 7++[5] at he
    rw [image6 a c6] at he
    exact he
  have ht6 : (a+c6)/10+(a+1)%10=5 := by
    simpa only [List.getLastD_concat] using
      congrArg (fun L : List Nat => L.getLastD 0) he6
  have ha4 : a=4 := by omega
  have hb2 : b=2 := by dsimp only [a] at ha4; omega
  have hc50 : c5=0 := by dsimp only [a] at ha4; omega
  have hq10 : q=10 := by dsimp only [b] at hb2; omega
  have hc10 : c1=0 := by dsimp only [q,p] at hq10; omega
  have hc30 : c3=0 := by dsimp only [q,p] at hq10; omega
  refine ⟨P1,P2,P3,P4,P5,P6,h1,?_,?_,?_,?_,?_,hc10,hc30,hc50⟩
  · simpa only [hc10,Nat.add_zero] using h2
  · simpa only [p,hc10,Nat.add_zero] using h3
  · simpa only [hq10] using h4
  · simpa only [hb2] using h5
  · simpa only [ha4] using h6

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
  rw [hroot,List.append_assoc]

#print axioms opening_four_thirteen_corridor
#print axioms returning_full_four_thirteen_corridor
#print axioms returning_cap_four_thirteen_corridor
end NeutralNineCap.EightBulkFourThirteenCorridor
