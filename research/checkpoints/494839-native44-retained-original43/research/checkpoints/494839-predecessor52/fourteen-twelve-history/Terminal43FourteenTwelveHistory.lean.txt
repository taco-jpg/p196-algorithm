import P196.W20ScalarT240.Terminal43TwelveHistory
import P196.W20ScalarT240.Terminal42EightSixCut
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

/-! Actual43 [11,12,14,12,13] earlier-history source candidate.
The existing TwelveHistory and EightSixCut endpoints are reused.
Both admissible fifth histories are retained; the preliminary unique
[2,0,4,3,9,13] target was too strong without an additional argument.
Credited list/projection helpers are copied from earlier W20 sources.
SOURCE ONLY: compilation, official replay and axiom audit remain pending. -/
namespace W20ScalarT240.Terminal43FourteenTwelveHistory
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
    (he : partialEdgeB t Q Z c = true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1) = Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0 = Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  rw [take_succ_getD Q 4 (by omega),four_prefix Q (by omega)] <;> rfl

private theorem six_prefix (Q : List Nat) (hQ : 6≤Q.length) :
    Q.take 6=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0,Q.getD 5 0] := by
  rw [take_succ_getD Q 5 (by omega),five_prefix Q (by omega)] <;> rfl

private theorem getD_take_lt (Q : List Nat) (n j : Nat) (hj : j<n) :
    (Q.take n).getD j 0=Q.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj]

private theorem phase42_fourteen_third (z c : Nat)
    (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,8,z] [11,12,14] c=true) :
    z=6 ∨ z=15 := by
  have h := congrArg (fun P : List Nat => P.getD 2 0)
    (stationary_output 42 _ _ _ (by decide) he)
  change z%10+(8+(z+c)/10)%10=14 at h
  have bit : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases bit with bit | bit <;> simp [bit] at h <;> omega

private theorem phase41_fifteen_third (z c : Nat)
    (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 41 [2,4,z] [4,8,15] c=true) :
    z=7 ∧ c=1 := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 4+(4+(z+c)/10)%10=8 at e1
  change z%10+(z+c)%10=15 at e2
  have bit : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases bit with bit | bit <;> simp [bit] at e1 <;> omega

private theorem phase40_seven_third_inverse (p c : Nat)
    (hp : p≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,0,4,p] [2,4,7] c=true) :
    p=3 ∨ p=12 := by
  have h := congrArg (fun P : List Nat => P.getD 2 0)
    (moving_output 40 _ _ _ (by decide) he)
  change p%10+(4+(p+c)/10)%10=7 at h
  have bit : (p+c)/10=0 ∨ (p+c)/10=1 := by omega
  rcases bit with bit | bit <;> simp [bit] at h <;> omega

private theorem phase42_twelve_fourth (d c : Nat)
    (hd : d≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,8,15,d] [11,12,14,12] c=true) :
    d=6 ∨ d=15 := by
  have h := congrArg (fun P : List Nat => P.getD 3 0)
    (stationary_output 42 _ _ _ (by decide) he)
  change (d+1)%10+(15+(d+c)/10)%10=12 at h
  have bit : (d+c)/10=0 ∨ (d+c)/10=1 := by omega
  rcases bit with bit | bit <;> simp [bit] at h <;> omega

private theorem phase41_six_fifteen_fourth (w c d : Nat)
    (hw : w≤18) (hc : c≤1) (hd : d=6 ∨ d=15)
    (he : partialEdgeB 41 [2,4,7,w] [4,8,15,d] c=true) :
    (w=13 ∧ c=0 ∧ d=6) ∨ (w=17 ∧ c=1 ∧ d=15) := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 7+(7+(w+c)/10)%10=15 at e2
  change w%10+(w+c)%10=d at e3
  have bit : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  have cbit : c=0 ∨ c=1 := by omega
  rcases bit with bit | bit <;> rcases cbit with rfl | rfl <;>
    rcases hd with hd | hd <;> simp [bit] at e2 <;> omega

private theorem phase40_seven_fourth_upper (p q c w : Nat)
    (hq : q≤18) (hc : c≤1) (hp : p=3 ∨ p=12)
    (he : partialEdgeB 40 [2,0,4,p,q] [2,4,7,w] c=true) :
    w≤13 := by
  have h := congrArg (fun P : List Nat => P.getD 3 0)
    (moving_output 40 _ _ _ (by decide) he)
  change (q+p/10)%10+(p+(q+c)/10)%10=w at h
  have bit : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  have hlo : (q+p/10)%10<10 := Nat.mod_lt _ (by decide)
  rcases hp with rfl | rfl <;> rcases bit with bit | bit <;>
    simp [bit] at h hlo <;> omega

private theorem phase40_thirteen_fourth_inverse (p q c : Nat)
    (hq : q≤18) (hc : c≤1) (hp : p=3 ∨ p=12)
    (he : partialEdgeB 40 [2,0,4,p,q] [2,4,7,13] c=true) :
    p=3 ∧ q=9 ∧ c=1 := by
  have h := congrArg (fun P : List Nat => P.getD 3 0)
    (moving_output 40 _ _ _ (by decide) he)
  change (q+p/10)%10+(p+(q+c)/10)%10=13 at h
  have bit : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases hp with rfl | rfl <;> rcases bit with bit | bit <;>
    simp [bit] at h <;> omega

private theorem phase42_thirteen_fifth (y c : Nat)
    (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,8,15,6,y] [11,12,14,12,13] c=true) :
    y=7 ∨ y=16 := by
  have h := congrArg (fun P : List Nat => P.getD 4 0)
    (stationary_output 42 _ _ _ (by decide) he)
  change y%10+(6+(y+c)/10)%10=13 at h
  have bit : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
  rcases bit with bit | bit <;> simp [bit] at h <;> omega

private theorem phase41_thirteen_fifth_pair (w c y : Nat)
    (hw : w≤18) (hc : c≤1) (hy : y=7 ∨ y=16)
    (he : partialEdgeB 41 [2,4,7,13,w] [4,8,15,6,y] c=true) :
    (w=3 ∧ c=0 ∧ y=7) ∨ (w=7 ∧ c=1 ∧ y=16) := by
  have out := stationary_output 41 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change 3+(13+(w+c)/10)%10=6 at e3
  change (w+1)%10+(w+c)%10=y at e4
  have bit : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  have cbit : c=0 ∨ c=1 := by omega
  rcases bit with bit | bit <;> rcases cbit with rfl | rfl <;>
    rcases hy with hy | hy <;> simp [bit] at e3 <;> omega

private theorem phase40_nine_fifth_pair (f c w : Nat)
    (hf : f≤18) (hc : c≤1) (hw : w=3 ∨ w=7)
    (he : partialEdgeB 40 [2,0,4,3,9,f] [2,4,7,13,w] c=true) :
    (f=13 ∧ w=3) ∨ (f=17 ∧ w=7) := by
  have out := moving_output 40 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change 9+(3+(9+(f+c)/10)/10)%10=13 at e3
  change f%10+(9+(f+c)/10)%10=w at e4
  have bit : (f+c)/10=0 ∨ (f+c)/10=1 := by omega
  rcases bit with bit | bit <;> rcases hw with hw | hw <;>
    simp [bit] at e3 e4 <;> omega

/-- Original43's fourteen-twelve-thirteen prefix has two paired earlier histories.
No branch is deleted on the basis of independent suffix inlets. -/
theorem caps_phase43_fourteen_twelve_thirteen_earlier
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 5=[11,12,14,12,13]) :
    highCarry (b+41) (rows.getD (b+41) []) 4=0 ∧
    highCarry (b+40) (rows.getD (b+40) []) 5=1 ∧
    (((rows.getD (b+41) []).take 5=[2,4,7,13,3] ∧
      highCarry (b+41) (rows.getD (b+41) []) 5=0 ∧
      (rows.getD (b+42) []).take 5=[4,8,15,6,7] ∧
      (rows.getD (b+40) []).take 6=[2,0,4,3,9,13]) ∨
     ((rows.getD (b+41) []).take 5=[2,4,7,13,7] ∧
      highCarry (b+41) (rows.getD (b+41) []) 5=1 ∧
      (rows.getD (b+42) []).take 5=[4,8,15,6,16] ∧
      (rows.getD (b+40) []).take 6=[2,0,4,3,9,17])) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s j : Nat) := (Q s).getD j 0
  let c (s j : Nat) := highCarry (b+s) (Q s) j
  change (Q 43).take 5=[11,12,14,12,13] at h43
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤43) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have second43 : (Q 43).getD 1 0=12 := by
    have h := congrArg (fun P : List Nat => P.getD 1 0) h43
    simpa only [getD_take_lt (Q 43) 5 1 (by decide)] using h
  have history := Terminal43TwelveHistory.caps_phase43_second_twelve_history
    width rows hc b hb second43
  have p40three : (Q 40).take 3=[2,0,4] := history.1
  have second41 : a 41 1=4 := history.2.1
  have second42 : a 42 1=8 := history.2.2.2
  have hhead (s : Nat) (hs0 : 41≤s) (hs1 : s≤42) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_eq_bulk_outside_exceptions width rows hc (b+s)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have ports :
      (leftRow (b+41)).getD (cut (b+41)%20) 0=2 ∧
      (leftRow (b+42)).getD (cut (b+42)%20) 0=4 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head41 : a 41 0=2 := (hhead 41 (by decide) (by decide)).trans ports.1
  have head42 : a 42 0=4 := (hhead 42 (by decide) (by decide)).trans ports.2
  have p41three : (Q 41).take 3=[2,4,a 41 2] := by
    have h := three_prefix (Q 41) (by have := hlen 41 (by decide); omega)
    change (Q 41).take 3=[a 41 0,a 41 1,a 41 2] at h
    simpa only [head41,second41] using h
  have p42three : (Q 42).take 3=[4,8,a 42 2] := by
    have h := three_prefix (Q 42) (by have := hlen 42 (by decide); omega)
    change (Q 42).take 3=[a 42 0,a 42 1,a 42 2] at h
    simpa only [head42,second42] using h
  have p40four : (Q 40).take 4=[2,0,4,a 40 3] := by
    rw [take_succ_getD (Q 40) 3 (by have := hlen 40 (by decide); omega),p40three] <;> rfl
  have p40five : (Q 40).take 5=[2,0,4,a 40 3,a 40 4] := by
    rw [take_succ_getD (Q 40) 4 (by have := hlen 40 (by decide); omega),p40four] <;> rfl
  have p40six : (Q 40).take 6=[2,0,4,a 40 3,a 40 4,a 40 5] := by
    rw [take_succ_getD (Q 40) 5 (by have := hlen 40 (by decide); omega),p40five] <;> rfl
  have p41four : (Q 41).take 4=[2,4,a 41 2,a 41 3] := by
    rw [take_succ_getD (Q 41) 3 (by have := hlen 41 (by decide); omega),p41three] <;> rfl
  have p41five : (Q 41).take 5=[2,4,a 41 2,a 41 3,a 41 4] := by
    rw [take_succ_getD (Q 41) 4 (by have := hlen 41 (by decide); omega),p41four] <;> rfl
  have p42four : (Q 42).take 4=[4,8,a 42 2,a 42 3] := by
    rw [take_succ_getD (Q 42) 3 (by have := hlen 42 (by decide); omega),p42three] <;> rfl
  have p42five : (Q 42).take 5=[4,8,a 42 2,a 42 3,a 42 4] := by
    rw [take_succ_getD (Q 42) 4 (by have := hlen 42 (by decide); omega),p42four] <;> rfl
  have p43three : (Q 43).take 3=[11,12,14] := by
    have h := congrArg (fun P : List Nat => P.take 3) h43
    simpa only [List.take_take] using h
  have p43four : (Q 43).take 4=[11,12,14,12] := by
    have h := congrArg (fun P : List Nat => P.take 4) h43
    simpa only [List.take_take] using h
  have e42three := caps_window_partial_edge width rows hc b hb
    42 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 42 ((Q 42).take 3) ((Q 43).take 3) (c 42 3)=true at e42three
  rw [p42three,p43three] at e42three
  have g42three := partial_bounds 42 _ _ _ e42three
  have third42choices := phase42_fourteen_third (a 42 2) (c 42 3)
    (g42three.1 _ (by simp)) g42three.2 e42three
  have third42 : a 42 2=15 := by
    rcases third42choices with h6 | h15
    · exfalso
      apply Terminal42EightSixCut.caps_phase42_eight_six_excluded width rows hc b hb
      simpa only [h6] using p42three
    · exact h15
  have e41three := caps_window_partial_edge width rows hc b hb
    41 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 41 ((Q 41).take 3) ((Q 42).take 3) (c 41 3)=true at e41three
  rw [p41three,p42three,third42] at e41three
  have g41three := partial_bounds 41 _ _ _ e41three
  obtain ⟨third41,carry413⟩ := phase41_fifteen_third (a 41 2) (c 41 3)
    (g41three.1 _ (by simp)) g41three.2 e41three
  have e40four := caps_window_partial_edge width rows hc b hb
    40 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 40 ((Q 40).take 4) ((Q 41).take 3) (c 40 4)=true at e40four
  rw [p40four,p41three,third41] at e40four
  have g40four := partial_bounds 40 _ _ _ e40four
  have fourth40choices := phase40_seven_third_inverse (a 40 3) (c 40 4)
    (g40four.1 _ (by simp)) g40four.2 e40four
  have e42four := caps_window_partial_edge width rows hc b hb
    42 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 42 ((Q 42).take 4) ((Q 43).take 4) (c 42 4)=true at e42four
  rw [p42four,p43four,third42] at e42four
  have g42four := partial_bounds 42 _ _ _ e42four
  have fourth42choices := phase42_twelve_fourth (a 42 3) (c 42 4)
    (g42four.1 _ (by simp)) g42four.2 e42four
  have e41four := caps_window_partial_edge width rows hc b hb
    41 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 41 ((Q 41).take 4) ((Q 42).take 4) (c 41 4)=true at e41four
  rw [p41four,p42four,third41,third42] at e41four
  have g41four := partial_bounds 41 _ _ _ e41four
  have fourth41choices := phase41_six_fifteen_fourth (a 41 3) (c 41 4) (a 42 3)
    (g41four.1 _ (by simp)) g41four.2 fourth42choices e41four
  have e40five := caps_window_partial_edge width rows hc b hb
    40 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 40 ((Q 40).take 5) ((Q 41).take 4) (c 40 5)=true at e40five
  rw [p40five,p41four,third41] at e40five
  have g40five := partial_bounds 40 _ _ _ e40five
  have upper41 := phase40_seven_fourth_upper (a 40 3) (a 40 4) (c 40 5) (a 41 3)
    (g40five.1 _ (by simp)) g40five.2 fourth40choices e40five
  have fixed_four : a 41 3=13 ∧ c 41 4=0 ∧ a 42 3=6 := by
    rcases fourth41choices with h | ⟨h17,_,_⟩
    · exact h
    · omega
  obtain ⟨fourth41,carry414,fourth42⟩ := fixed_four
  rw [fourth41] at e40five
  obtain ⟨fourth40,fifth40,carry405⟩ := phase40_thirteen_fourth_inverse
    (a 40 3) (a 40 4) (c 40 5)
    (g40five.1 _ (by simp)) g40five.2 fourth40choices e40five
  have e42five := caps_window_partial_edge width rows hc b hb
    42 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 42 ((Q 42).take 5) ((Q 43).take 5) (c 42 5)=true at e42five
  rw [p42five,h43,third42,fourth42] at e42five
  have g42five := partial_bounds 42 _ _ _ e42five
  have fifth42choices := phase42_thirteen_fifth (a 42 4) (c 42 5)
    (g42five.1 _ (by simp)) g42five.2 e42five
  have e41five := caps_window_partial_edge width rows hc b hb
    41 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 41 ((Q 41).take 5) ((Q 42).take 5) (c 41 5)=true at e41five
  rw [p41five,p42five,third41,fourth41,third42,fourth42] at e41five
  have g41five := partial_bounds 41 _ _ _ e41five
  have fifth41choices := phase41_thirteen_fifth_pair (a 41 4) (c 41 5) (a 42 4)
    (g41five.1 _ (by simp)) g41five.2 fifth42choices e41five
  have fifth41domain : a 41 4=3 ∨ a 41 4=7 := by
    rcases fifth41choices with h | h <;> omega
  have e40six := caps_window_partial_edge width rows hc b hb
    40 (by decide) 6 (by decide) hw6
  change partialEdgeB 40 ((Q 40).take 6) ((Q 41).take 5) (c 40 6)=true at e40six
  rw [p40six,p41five,fourth40,fifth40,third41,fourth41] at e40six
  have g40six := partial_bounds 40 _ _ _ e40six
  have sixth40choices := phase40_nine_fifth_pair (a 40 5) (c 40 6) (a 41 4)
    (g40six.1 _ (by simp)) g40six.2 fifth41domain e40six
  refine ⟨carry414,carry405,?_⟩
  rcases fifth41choices with ⟨fifth413,carry4150,fifth427⟩ |
      ⟨fifth417,carry4151,fifth4216⟩
  · have sixth4013 : a 40 5=13 := by
      rcases sixth40choices with h | h <;> omega
    have final41 : (Q 41).take 5=[2,4,7,13,3] := by
      simpa only [third41,fourth41,fifth413] using p41five
    have final42 : (Q 42).take 5=[4,8,15,6,7] := by
      simpa only [third42,fourth42,fifth427] using p42five
    have final40 : (Q 40).take 6=[2,0,4,3,9,13] := by
      simpa only [fourth40,fifth40,sixth4013] using p40six
    exact Or.inl ⟨final41,carry4150,final42,final40⟩
  · have sixth4017 : a 40 5=17 := by
      rcases sixth40choices with h | h <;> omega
    have final41 : (Q 41).take 5=[2,4,7,13,7] := by
      simpa only [third41,fourth41,fifth417] using p41five
    have final42 : (Q 42).take 5=[4,8,15,6,16] := by
      simpa only [third42,fourth42,fifth4216] using p42five
    have final40 : (Q 40).take 6=[2,0,4,3,9,17] := by
      simpa only [fourth40,fifth40,sixth4017] using p40six
    exact Or.inr ⟨final41,carry4151,final42,final40⟩

#print axioms caps_phase43_fourteen_twelve_thirteen_earlier
end W20ScalarT240.Terminal43FourteenTwelveHistory
