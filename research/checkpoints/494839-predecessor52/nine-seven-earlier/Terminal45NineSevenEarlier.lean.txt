import P196.W20ScalarT240.Head9Third43Cut
import P196.W20ScalarT240.Terminal42FifthBounds
import P196.W20ScalarT240.Terminal43TwelveHistory
import P196.W20ScalarT240.Terminal43TwelvePrefixBounds
import P196.W20ScalarT240.Head45EarlierSeconds
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

/-! Source candidate for the remaining head45-nine/seven branch.
The existing phase42_ten_two_fifth_bound is reused, not reproved.
Private physical projections are credited copies of the earlier W20 modules.
The public adapter uses only the original caps and its actual row carries.
This source has not yet been registered in a canonical gate.
SOURCE ONLY: compilation, official replay and axiom audit remain pending. -/
namespace W20ScalarT240.Terminal45NineSevenEarlier
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t=1) (he : partialEdgeB t Q Z c=true) :
    (partialRaw t Q c).drop 1=Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c=true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  rw [take_succ_getD Q 2 (by omega),take_succ_getD Q 1 (by omega),
    take_succ_getD Q 0 (by omega)] <;> rfl

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  rw [take_succ_getD Q 4 (by omega),four_prefix Q (by omega)] <;> rfl

private theorem getD_take_lt (Q : List Nat) (n j : Nat) (hj : j<n) :
    (Q.take n).getD j 0=Q.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj]

private theorem phase44_nine_seven_four_profile (z x y c : Nat)
    (hz : z≤18) (hx : x≤18) (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 44 [3,6,z,x,y] [9,7,7,14] c=true) :
    (z=1 ∨ z=10) ∧ (x=6 ∨ x=15) ∧ (y=8 ∨ y=17) := by
  have out := moving_output 44 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change z%10+(6+(z+(x+(y+c)/10)/10)/10)%10=7 at e1
  change (x+z/10)%10+(z+(x+(y+c)/10)/10)%10=7 at e2
  change (y+(x+z/10)/10)%10+(x+(y+c)/10)%10=14 at e3
  have h3 : (y+c)/10≤1 := by omega
  have h2 : (x+(y+c)/10)/10≤1 := by omega
  have h1 : (z+(x+(y+c)/10)/10)/10≤1 := by omega
  have hz' : z=1 ∨ z=10 := by
    have bit : (z+(x+(y+c)/10)/10)/10=0 ∨
        (z+(x+(y+c)/10)/10)/10=1 := by omega
    rcases bit with bit | bit <;> simp [bit] at e1 <;> omega
  have hx' : x=6 ∨ x=15 := by
    have bit : (x+(y+c)/10)/10=0 ∨ (x+(y+c)/10)/10=1 := by omega
    rcases hz' with rfl | rfl <;> rcases bit with bit | bit <;>
      simp [bit] at e2 <;> omega
  have hy' : y=8 ∨ y=17 := by
    have bit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
    rcases hz' with rfl | rfl <;> rcases hx' with rfl | rfl <;>
      rcases bit with bit | bit <;> simp [bit] at e3 <;> omega
  exact ⟨hz',hx',hy'⟩

private theorem phase43_nine_seven_four_choices (a b c x y : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤1)
    (hx : x=1 ∨ x=10) (hy : y=6 ∨ y=15)
    (he : partialEdgeB 43 [11,12,a,b] [3,6,x,y] c=true) :
    (a=10 ∧ x=1 ∧
      ((b=2 ∧ c=1 ∧ y=6) ∨ (b=7 ∧ c=0 ∧ y=15))) ∨
    (a=14 ∧ x=10 ∧
      ((b=12 ∧ c=1 ∧ y=6) ∨ (b=17 ∧ c=0 ∧ y=15))) := by
  have out := stationary_output 43 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 3+(12+(a+(b+c)/10)/10)%10=6 at e1
  change (a+1)%10+(a+(b+c)/10)%10=x at e2
  change (b+(a+1)/10)%10+(b+c)%10=y at e3
  have h3 : (b+c)/10≤1 := by omega
  have h2 : (a+(b+c)/10)/10≤1 := by omega
  have hone : (a+(b+c)/10)/10=1 := by
    have bit : (a+(b+c)/10)/10=0 ∨ (a+(b+c)/10)/10=1 := by omega
    rcases bit with bit | bit <;> simp [bit] at e1 <;> omega
  have hcases :
      (a=10 ∧ x=1 ∧ (b+c)/10=0) ∨
      (a=14 ∧ x=10 ∧ (b+c)/10=1) := by
    have bit : (b+c)/10=0 ∨ (b+c)/10=1 := by omega
    rcases bit with bit | bit <;> rcases hx with hx | hx <;>
      simp [bit] at e2 hone <;> omega
  rcases hcases with ⟨rfl,hx1,hzero⟩ | ⟨rfl,hx10,hcarry⟩
  · change (b+1)%10+(b+c)%10=y at e3
    refine Or.inl ⟨rfl,hx1,?_⟩
    rcases hy with hy6 | hy15
    · exact Or.inl ⟨by omega,by omega,hy6⟩
    · exact Or.inr ⟨by omega,by omega,hy15⟩
  · change (b+1)%10+(b+c)%10=y at e3
    refine Or.inr ⟨rfl,hx10,?_⟩
    rcases hy with hy6 | hy15
    · exact Or.inl ⟨by omega,by omega,hy6⟩
    · exact Or.inr ⟨by omega,by omega,hy15⟩

private theorem phase43_ten_two_d_fifth_lower (w c v : Nat)
    (hw : w≤18) (hc : c≤1) (hv : v=8 ∨ v=17)
    (he : partialEdgeB 43 [11,12,10,2,w] [3,6,1,6,v] c=true) :
    14≤w := by
  have out := stationary_output 43 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change 3+(2+(w+c)/10)%10=6 at e3
  change w%10+(w+c)%10=v at e4
  have bit : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  rcases bit with bit | bit <;> simp [bit] at e3 <;>
    rcases hv with hv | hv <;> omega

private theorem phase42_fourteen_fourth_le_sixteen (z d c v : Nat)
    (hz : z≤18) (hd : d≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,8,z,d] [11,12,14,v] c=true) :
    v≤16 := by
  have out := stationary_output 42 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change z%10+(8+(z+(d+c)/10)/10)%10=14 at e2
  change (d+z/10)%10+(z+(d+c)/10)%10=v at e3
  have h3 : (d+c)/10≤1 := by omega
  have h2 : (z+(d+c)/10)/10≤1 := by omega
  have hz' : z=6 ∨ z=15 := by
    have bit : (z+(d+c)/10)/10=0 ∨ (z+(d+c)/10)/10=1 := by omega
    rcases bit with bit | bit <;> simp [bit] at e2 <;> omega
  have hlo : (d+z/10)%10<10 := Nat.mod_lt _ (by decide)
  have bit : (d+c)/10=0 ∨ (d+c)/10=1 := by omega
  rcases hz' with rfl | rfl <;> rcases bit with bit | bit <;>
    simp [bit] at e3 hlo <;> omega

private theorem phase43_fourteen_twelve_d_fifth (w c v : Nat)
    (hw : w≤18) (hc : c≤1) (hv : v=8 ∨ v=17)
    (he : partialEdgeB 43 [11,12,14,12,w] [3,6,10,6,v] c=true) :
    (w=13 ∧ c=1 ∧ v=8) ∨ (w=18 ∧ c=0 ∧ v=17) := by
  have out := stationary_output 43 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change 3+(12+(w+c)/10)%10=6 at e3
  change (w+1)%10+(w+c)%10=v at e4
  have bit : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  have hc' : c=0 ∨ c=1 := by omega
  rcases bit with bit | bit <;> rcases hc' with rfl | rfl <;>
    rcases hv with hv | hv <;> simp [bit] at e3 <;> omega

/-- The surviving nine/seven/fourteen head branch has one earlier four-prefix.
Every omitted suffix inlet belongs to its original row and depth. -/
theorem caps_head45_nine_seven_fourteen_earlier_four
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h45 : (rows.getD (b+45) []).take 4=[9,7,7,14]) :
    (rows.getD (b+43) []).take 4=[11,12,14,12] ∧
    highCarry (b+43) (rows.getD (b+43) []) 4=1 ∧
    (rows.getD (b+44) []).take 4=[3,6,10,6] := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s j : Nat) := (Q s).getD j 0
  let c (s j : Nat) := highCarry (b+s) (Q s) j
  change (Q 45).take 4=[9,7,7,14] at h45
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤45) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead (s : Nat) (hs0 : 42≤s) (hs1 : s≤44) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s) (by omega) (by omega)
  have ports :
      (leftRow (b+42)).getD (cut (b+42)%20) 0=4 ∧
      (leftRow (b+43)).getD (cut (b+43)%20) 0=11 ∧
      (leftRow (b+44)).getD (cut (b+44)%20) 0=3 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head42 : a 42 0=4 := (hhead 42 (by decide) (by decide)).trans ports.1
  have head43 : a 43 0=11 := (hhead 43 (by decide) (by decide)).trans ports.2.1
  have head44 : a 44 0=3 := (hhead 44 (by decide) (by decide)).trans ports.2.2
  have head45 : (Q 45).getD 0 0=9 := by
    have h := congrArg (fun P : List Nat => P.getD 0 0) h45
    simpa only [getD_take_lt (Q 45) 4 0 (by decide)] using h
  obtain ⟨second43,second44,_⟩ :=
    Head45EarlierSeconds.caps_head45_nine_forces_earlier_seconds
      width rows hc b hb head45
  change a 43 1=12 at second43
  change a 44 1=6 at second44
  have p42four : (Q 42).take 4=[4,a 42 1,a 42 2,a 42 3] := by
    have h := four_prefix (Q 42) (by have := hlen 42 (by decide); omega)
    change (Q 42).take 4=[a 42 0,a 42 1,a 42 2,a 42 3] at h
    simpa only [head42] using h
  have p43four : (Q 43).take 4=[11,12,a 43 2,a 43 3] := by
    have h := four_prefix (Q 43) (by have := hlen 43 (by decide); omega)
    change (Q 43).take 4=[a 43 0,a 43 1,a 43 2,a 43 3] at h
    simpa only [head43,second43] using h
  have p44four : (Q 44).take 4=[3,6,a 44 2,a 44 3] := by
    have h := four_prefix (Q 44) (by have := hlen 44 (by decide); omega)
    change (Q 44).take 4=[a 44 0,a 44 1,a 44 2,a 44 3] at h
    simpa only [head44,second44] using h
  have p42five : (Q 42).take 5=[4,a 42 1,a 42 2,a 42 3,a 42 4] := by
    rw [take_succ_getD (Q 42) 4 (by have := hlen 42 (by decide); omega),p42four] <;> rfl
  have p43five : (Q 43).take 5=[11,12,a 43 2,a 43 3,a 43 4] := by
    rw [take_succ_getD (Q 43) 4 (by have := hlen 43 (by decide); omega),p43four] <;> rfl
  have p44five : (Q 44).take 5=[3,6,a 44 2,a 44 3,a 44 4] := by
    rw [take_succ_getD (Q 44) 4 (by have := hlen 44 (by decide); omega),p44four] <;> rfl
  have e44 := caps_window_partial_edge width rows hc b hb
    44 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 44 ((Q 44).take 5) ((Q 45).take 4) (c 44 5)=true at e44
  rw [p44five,h45] at e44
  have g44 := partial_bounds 44 _ _ _ e44
  have profile44 := phase44_nine_seven_four_profile
    (a 44 2) (a 44 3) (a 44 4) (c 44 5)
    (g44.1 _ (by simp)) (g44.1 _ (by simp)) (g44.1 _ (by simp)) g44.2 e44
  have e43 := caps_window_partial_edge width rows hc b hb
    43 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 43 ((Q 43).take 4) ((Q 44).take 4) (c 43 4)=true at e43
  rw [p43four,p44four] at e43
  have g43 := partial_bounds 43 _ _ _ e43
  have choices := phase43_nine_seven_four_choices
    (a 43 2) (a 43 3) (c 43 4) (a 44 2) (a 44 3)
    (g43.1 _ (by simp)) (g43.1 _ (by simp)) g43.2
    profile44.1 profile44.2.1 e43
  rcases choices with ⟨ha10,hz1,hfourth⟩ | ⟨ha14,hz10,hfourth⟩
  · rcases hfourth with ⟨hb2,_,hv6⟩ | ⟨hb7,_,_⟩
    · exfalso
      have e43five := caps_window_partial_edge width rows hc b hb
        43 (by decide) 5 (by decide) (by omega)
      change partialEdgeB 43 ((Q 43).take 5) ((Q 44).take 5) (c 43 5)=true at e43five
      rw [p43five,p44five,ha10,hb2,hz1,hv6] at e43five
      have g43five := partial_bounds 43 _ _ _ e43five
      have lower := phase43_ten_two_d_fifth_lower
        (a 43 4) (c 43 5) (a 44 4)
        (g43five.1 _ (by simp)) g43five.2 profile44.2.2 e43five
      have e42five := caps_window_partial_edge width rows hc b hb
        42 (by decide) 5 (by decide) (by omega)
      change partialEdgeB 42 ((Q 42).take 5) ((Q 43).take 5) (c 42 5)=true at e42five
      rw [p42five,p43five,ha10,hb2] at e42five
      have g42five := partial_bounds 42 _ _ _ e42five
      have upper := Head9Third43Cut.phase42_ten_two_fifth_bound
        (a 42 1) (a 42 2) (a 42 3) (a 42 4) (c 42 5) (a 43 4)
        (g42five.1 _ (by simp)) (g42five.1 _ (by simp))
        (g42five.1 _ (by simp)) (g42five.1 _ (by simp)) g42five.2 e42five
      omega
    · exfalso
      have exact3 : (Q 43).take 3=[11,12,10] := by
        have h := three_prefix (Q 43) (by have := hlen 43 (by decide); omega)
        change (Q 43).take 3=[a 43 0,a 43 1,a 43 2] at h
        simpa only [head43,second43,ha10] using h
      have small := (Terminal43TwelvePrefixBounds.caps_phase43_twelve_ten_fourth_bounds
        width rows hc b hb exact3).2
      change a 43 3≤4 at small
      omega
  · rcases hfourth with ⟨hb12,hcarry,hv6⟩ | ⟨hb17,_,_⟩
    · have exact43 := p43four
      rw [ha14,hb12] at exact43
      have exact44 := p44four
      rw [hz10,hv6] at exact44
      exact ⟨exact43,hcarry,exact44⟩
    · exfalso
      have history := Terminal43TwelveHistory.caps_phase43_second_twelve_history
        width rows hc b hb second43
      have second42 : a 42 1=8 := history.2.2.2
      have e42four := caps_window_partial_edge width rows hc b hb
        42 (by decide) 4 (by decide) (by omega)
      change partialEdgeB 42 ((Q 42).take 4) ((Q 43).take 4) (c 42 4)=true at e42four
      rw [p42four,p43four,second42,ha14,hb17] at e42four
      have g42four := partial_bounds 42 _ _ _ e42four
      have upper := phase42_fourteen_fourth_le_sixteen
        (a 42 2) (a 42 3) (c 42 4) 17
        (g42four.1 _ (by simp)) (g42four.1 _ (by simp)) g42four.2 e42four
      omega

/-- The same remaining45 four-prefix already fixes the fifth cells of43/44.
The established42 fifth bound removes the eighteen alternative. -/
theorem caps_head45_nine_seven_fourteen_earlier_five
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h45 : (rows.getD (b+45) []).take 4=[9,7,7,14]) :
    (rows.getD (b+43) []).take 5=[11,12,14,12,13] ∧
    highCarry (b+43) (rows.getD (b+43) []) 5=1 ∧
    (rows.getD (b+44) []).take 5=[3,6,10,6,8] := by
  have earlier := caps_head45_nine_seven_fourteen_earlier_four width rows hc b hb h45
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s j : Nat) := (Q s).getD j 0
  let c (s j : Nat) := highCarry (b+s) (Q s) j
  change (Q 45).take 4=[9,7,7,14] at h45
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤45) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p43four : (Q 43).take 4=[11,12,14,12] := earlier.1
  have p44four : (Q 44).take 4=[3,6,10,6] := earlier.2.2
  have p43five : (Q 43).take 5=[11,12,14,12,a 43 4] := by
    rw [take_succ_getD (Q 43) 4 (by have := hlen 43 (by decide); omega),p43four] <;> rfl
  have p44five : (Q 44).take 5=[3,6,10,6,a 44 4] := by
    rw [take_succ_getD (Q 44) 4 (by have := hlen 44 (by decide); omega),p44four] <;> rfl
  have p43two : (Q 43).take 2=[11,12] := by
    have h := congrArg (fun P : List Nat => P.take 2) p43four
    simpa only [List.take_take] using h
  have third43 : a 43 2=14 := by
    have h := congrArg (fun P : List Nat => P.getD 2 0) p43four
    simpa only [getD_take_lt (Q 43) 4 2 (by decide)] using h
  have fourth43 : a 43 3=12 := by
    have h := congrArg (fun P : List Nat => P.getD 3 0) p43four
    simpa only [getD_take_lt (Q 43) 4 3 (by decide)] using h
  have bounds := Terminal42FifthBounds.caps_phase43_fifth_bounds width rows hc b hb p43two
  have upper := bounds.fourteen_twelve third43 fourth43
  change a 43 4≤16 at upper
  have e44 := caps_window_partial_edge width rows hc b hb
    44 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 44 ((Q 44).take 5) ((Q 45).take 4) (c 44 5)=true at e44
  rw [p44five,h45] at e44
  have g44 := partial_bounds 44 _ _ _ e44
  have profile44 := phase44_nine_seven_four_profile 10 6 (a 44 4) (c 44 5)
    (by decide) (by decide) (g44.1 _ (by simp)) g44.2 e44
  have e43 := caps_window_partial_edge width rows hc b hb
    43 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 43 ((Q 43).take 5) ((Q 44).take 5) (c 43 5)=true at e43
  rw [p43five,p44five] at e43
  have g43 := partial_bounds 43 _ _ _ e43
  have fifth := phase43_fourteen_twelve_d_fifth (a 43 4) (c 43 5) (a 44 4)
    (g43.1 _ (by simp)) g43.2 profile44.2.2 e43
  rcases fifth with ⟨ha13,hc1,hv8⟩ | ⟨ha18,_,_⟩
  · have final43 := p43five
    rw [ha13] at final43
    have final44 := p44five
    rw [hv8] at final44
    exact ⟨final43,hc1,final44⟩
  · omega

#print axioms caps_head45_nine_seven_fourteen_earlier_four
#print axioms caps_head45_nine_seven_fourteen_earlier_five
end W20ScalarT240.Terminal45NineSevenEarlier
