import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

/-!
Original moving24 bounds actual25 second by13. The actual stationary25
edge excludes26 second14. Combining the same28,27,26,25 depth2 edges
then forces the four actual second coefficients12,5,13,7 and actual
depth2 high carries H25=1,H27=0, independently at offsets0/80/160.
All public imports are accepted foundations. No pending research
theorem, new width premise, arbitrary suffix inlet or ordinary196
entry bridge is used. Nine private helpers have exact recorded origins.
SOURCE ONLY: review, compilation, official replay and audit pending.
-/
namespace W20ScalarT240.Terminal25SecondTwelve
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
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

private theorem two_prefix (Q : List Nat) (hQ : 2≤Q.length) :
    Q.take 2=[Q.getD 0 0,Q.getD 1 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  rw [h2,h1] <;> rfl

private theorem one_prefix (Q : List Nat) (hQ : 1≤Q.length) :
    Q.take 1=[Q.getD 0 0] := by
  have h := take_succ_getD Q 0 (by omega)
  simpa using h

private theorem phase28_head_seventeen (p k : Nat)
    (hp : p≤18) (hk : k≤1)
    (e : (p+1)%10+(9+(p+k)/10)%10=17) :
    p=7 := by
  have hj : (p+k)/10≤1 := by omega
  have bits : (p+k)/10=0 ∨ (p+k)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at e <;> omega

private theorem digit_high_one (x c T : Nat)
    (hx : x≤18) (hc : c≤1) (hhigh : (x+c)/10=1) (hT : T≠0)
    (he : (x+1)%10+(x+c)%10=T) :
    10≤x ∧ T+19=2*x+c := by
  have xne9 : x≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    simp [h9,hc1] at he
    omega
  have large : 10≤x := by omega
  have low : (x+1)%10=x-9 := by omega
  have high : (x+c)%10=x+c-10 := by omega
  rw [low,high] at he
  exact ⟨large,by omega⟩

private theorem phase24_eight_second_upper (p q c T : Nat)
    (hp : p≤18) (hq : q≤18) (hc : c≤1)
    (he : partialEdgeB 24 [14,p,q] [8,T] c=true) :
    T≤13 := by
  have out := moving_output 24 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change (p+1)%10+(14+(p+(q+c)/10)/10)%10=8 at e0
  change (q+(p+1)/10)%10+(p+(q+c)/10)%10=T at e1
  have hk : (q+c)/10≤1 := by omega
  have hj : (p+(q+c)/10)/10≤1 := by omega
  have choices : p=3 ∨ p=12 := by
    have bits : (p+(q+c)/10)/10=0 ∨ (p+(q+c)/10)/10=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at e0 <;> omega
  have high : (p+(q+c)/10)%10≤4 := by
    have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
    rcases choices with rfl | rfl <;>
      rcases bits with bit | bit <;> simp [bit]
  have low : (q+(p+1)/10)%10<10 := Nat.mod_lt _ (by decide)
  omega

private theorem phase25_second_fourteen_inverse (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : partialEdgeB 25 [8,a] [17,14] c=true) :
    a=17 ∧ c=0 := by
  have out := stationary_output 25 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change 8+(8+(a+c)/10)%10=17 at e0
  change a%10+(a+c)%10=14 at e1
  have hk : (a+c)/10≤1 := by omega
  have high_one : (a+c)/10=1 := by
    have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have ane9 : a≠9 := by
    intro h9
    have c1 : c=1 := by omega
    simp [h9,c1] at e1
  have large : 10≤a := by omega
  have lo : a%10=a-10 := by omega
  have hi : (a+c)%10=a+c-10 := by omega
  rw [lo,hi] at e1
  exact ⟨by omega,by omega⟩

private theorem phase27_two_seven_inverse (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : partialEdgeB 27 [14,a] [9,7] c=true) :
    a=13 ∧ c=0 := by
  have out := stationary_output 27 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change 4+(14+(a+c)/10)%10=9 at e0
  change (a+1)%10+(a+c)%10=7 at e1
  have high : (a+c)/10=1 := by
    have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have digits := digit_high_one a c 7 ha hc high (by decide) e1
  exact ⟨by omega,by omega⟩

private theorem phase26_two_thirteen_choices (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : partialEdgeB 26 [17,a] [14,13] c=true) :
    a=5 ∨ a=14 := by
  have out := stationary_output 26 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change (a+1)%10+(17+(a+c)/10)%10=13 at e1
  have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at e1 <;> omega

private theorem phase25_second_five_inverse (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : partialEdgeB 25 [8,a] [17,5] c=true) :
    a=12 ∧ c=1 := by
  have out := stationary_output 25 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change 8+(8+(a+c)/10)%10=17 at e0
  change a%10+(a+c)%10=5 at e1
  have high : (a+c)/10=1 := by
    have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have ane9 : a≠9 := by
    intro h9
    have c1 : c=1 := by omega
    simp [h9,c1] at e1
  have large : 10≤a := by omega
  have lo : a%10=a-10 := by omega
  have hi : (a+c)%10=a+c-10 := by omega
  rw [lo,hi] at e1
  exact ⟨by omega,by omega⟩

/-- The original moving24 edge bounds the actual25 second coefficient. -/
theorem caps_phase25_second_le_thirteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+25) []).getD 1 0≤13 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 25 1≤13
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hlen (s : Nat) (hs : s≤25) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have raw24 := caps_head_bulk_except45 width rows hc (b+24) (by omega) (by omega)
  have raw25 := caps_head_bulk_except45 width rows hc (b+25) (by omega) (by omega)
  have ports :
      (leftRow (b+24)).getD (cut (b+24)%20) 0=14 ∧
      (leftRow (b+25)).getD (cut (b+25)%20) 0=8 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head24 : a 24 0=14 := raw24.trans ports.1
  have head25 : a 25 0=8 := raw25.trans ports.2
  have p24 : (Q 24).take 3=[14,a 24 1,a 24 2] := by
    have hh := three_prefix (Q 24) (by have := hlen 24 (by decide); omega)
    change (Q 24).take 3=[a 24 0,a 24 1,a 24 2] at hh
    simpa only [head24] using hh
  have p25 : (Q 25).take 2=[8,a 25 1] := by
    have hh := two_prefix (Q 25) (by have := hlen 25 (by decide); omega)
    change (Q 25).take 2=[a 25 0,a 25 1] at hh
    simpa only [head25] using hh
  have edge := caps_window_partial_edge width rows hc b hb
    24 (by decide) 3 (by decide) hw3
  change partialEdgeB 24 ((Q 24).take 3) ((Q 25).take 2) (c 24 3)=true at edge
  rw [p24,p25] at edge
  have bounds := partial_bounds 24 _ _ _ edge
  exact phase24_eight_second_upper (a 24 1) (a 24 2) (c 24 3) (a 25 1)
    (bounds.1 _ (by simp)) (bounds.1 _ (by simp)) bounds.2 edge

/-- Actual26 second14 would require actual25 second17, violating its bound. -/
theorem caps_phase26_second_ne_fourteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+26) []).getD 1 0≠14 := by
  intro h14
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 26 1=14 at h14
  have upper := caps_phase25_second_le_thirteen width rows hc b hb
  change a 25 1≤13 at upper
  have hw6 := caps_width_six width rows hc
  have hw2 : 2≤width := by omega
  have hlen (s : Nat) (hs : s≤26) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have raw25 := caps_head_bulk_except45 width rows hc (b+25) (by omega) (by omega)
  have port25 : (leftRow (b+25)).getD (cut (b+25)%20) 0=8 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head25 : a 25 0=8 := raw25.trans port25
  have earlier := caps_phase26_heads width rows hc (b+26) (by omega) (by omega)
  have head26 : a 26 0=17 := earlier.1
  have p25 : (Q 25).take 2=[8,a 25 1] := by
    have hh := two_prefix (Q 25) (by have := hlen 25 (by decide); omega)
    change (Q 25).take 2=[a 25 0,a 25 1] at hh
    simpa only [head25] using hh
  have p26 : (Q 26).take 2=[17,14] := by
    have hh := two_prefix (Q 26) (by have := hlen 26 (by decide); omega)
    change (Q 26).take 2=[a 26 0,a 26 1] at hh
    simpa only [head26,h14] using hh
  have edge := caps_window_partial_edge width rows hc b hb
    25 (by decide) 2 (by decide) hw2
  change partialEdgeB 25 ((Q 25).take 2) ((Q 26).take 2) (c 25 2)=true at edge
  rw [p25,p26] at edge
  have bounds := partial_bounds 25 _ _ _ edge
  have forced := phase25_second_fourteen_inverse (a 25 1) (c 25 2)
    (bounds.1 _ (by simp)) bounds.2 edge
  omega

/-- Original caps force four actual second coefficients and two actual depth2 carries. -/
theorem caps_phase25_to28_seconds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+25) []).getD 1 0=12 ∧
    highCarry (b+25) (rows.getD (b+25) []) 2=1 ∧
    (rows.getD (b+26) []).getD 1 0=5 ∧
    (rows.getD (b+27) []).getD 1 0=13 ∧
    highCarry (b+27) (rows.getD (b+27) []) 2=0 ∧
    (rows.getD (b+28) []).getD 1 0=7 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 25 1=12 ∧ c 25 2=1 ∧ a 26 1=5 ∧
    a 27 1=13 ∧ c 27 2=0 ∧ a 28 1=7
  have hw6 := caps_width_six width rows hc
  have hw2 : 2≤width := by omega
  have hlen (s : Nat) (hs : s≤29) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have pairs (s : Nat) (hs : s≤29) :
      (Q s).take 2=[a s 0,a s 1] :=
    two_prefix (Q s) (by have := hlen s hs; omega)
  have hhead (s : Nat) (hs0 : 25≤s) (hs1 : s≤29) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s) (by omega) (by omega)
  have ports :
      (leftRow (b+25)).getD (cut (b+25)%20) 0=8 ∧
      (leftRow (b+26)).getD (cut (b+26)%20) 0=17 ∧
      (leftRow (b+27)).getD (cut (b+27)%20) 0=14 ∧
      (leftRow (b+28)).getD (cut (b+28)%20) 0=9 ∧
      (leftRow (b+29)).getD (cut (b+29)%20) 0=17 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head25 := (hhead 25 (by decide) (by decide)).trans ports.1
  have head26 := (hhead 26 (by decide) (by decide)).trans ports.2.1
  have head27 := (hhead 27 (by decide) (by decide)).trans ports.2.2.1
  have head28 := (hhead 28 (by decide) (by decide)).trans ports.2.2.2.1
  have head29 := (hhead 29 (by decide) (by decide)).trans ports.2.2.2.2
  have p25 : (Q 25).take 2=[8,a 25 1] := by
    simpa only [head25] using pairs 25 (by decide)
  have p26 : (Q 26).take 2=[17,a 26 1] := by
    simpa only [head26] using pairs 26 (by decide)
  have p27 : (Q 27).take 2=[14,a 27 1] := by
    simpa only [head27] using pairs 27 (by decide)
  have p28 : (Q 28).take 2=[9,a 28 1] := by
    simpa only [head28] using pairs 28 (by decide)
  have p29 : (Q 29).take 1=[17] := by
    have hh := one_prefix (Q 29) (by have := hlen 29 (by decide); omega)
    change (Q 29).take 1=[a 29 0] at hh
    simpa only [head29] using hh
  have e28 := caps_window_partial_edge width rows hc b hb
    28 (by decide) 2 (by decide) hw2
  change partialEdgeB 28 ((Q 28).take 2) ((Q 29).take 1) (c 28 2)=true at e28
  rw [p28,p29] at e28
  have g28 := partial_bounds 28 _ _ _ e28
  have out28 := moving_output 28 _ _ _ (by decide) e28
  have ehead := congrArg (fun P : List Nat => P.getD 0 0) out28
  change (a 28 1+1)%10+(9+(a 28 1+c 28 2)/10)%10=17 at ehead
  have second28 := phase28_head_seventeen (a 28 1) (c 28 2)
    (g28.1 _ (by simp)) g28.2 ehead
  have e27 := caps_window_partial_edge width rows hc b hb
    27 (by decide) 2 (by decide) hw2
  change partialEdgeB 27 ((Q 27).take 2) ((Q 28).take 2) (c 27 2)=true at e27
  rw [p27,p28,second28] at e27
  have g27 := partial_bounds 27 _ _ _ e27
  have data27 := phase27_two_seven_inverse (a 27 1) (c 27 2)
    (g27.1 _ (by simp)) g27.2 e27
  have e26 := caps_window_partial_edge width rows hc b hb
    26 (by decide) 2 (by decide) hw2
  change partialEdgeB 26 ((Q 26).take 2) ((Q 27).take 2) (c 26 2)=true at e26
  rw [p26,p27,data27.1] at e26
  have g26 := partial_bounds 26 _ _ _ e26
  have choices26 := phase26_two_thirteen_choices (a 26 1) (c 26 2)
    (g26.1 _ (by simp)) g26.2 e26
  have excluded26 := caps_phase26_second_ne_fourteen width rows hc b hb
  change a 26 1≠14 at excluded26
  have second26 : a 26 1=5 := choices26.resolve_right excluded26
  have e25 := caps_window_partial_edge width rows hc b hb
    25 (by decide) 2 (by decide) hw2
  change partialEdgeB 25 ((Q 25).take 2) ((Q 26).take 2) (c 25 2)=true at e25
  rw [p25,p26,second26] at e25
  have g25 := partial_bounds 25 _ _ _ e25
  have data25 := phase25_second_five_inverse (a 25 1) (c 25 2)
    (g25.1 _ (by simp)) g25.2 e25
  exact ⟨data25.1,data25.2,second26,data27.1,data27.2,second28⟩

#print axioms caps_phase25_second_le_thirteen
#print axioms caps_phase26_second_ne_fourteen
#print axioms caps_phase25_to28_seconds
end W20ScalarT240.Terminal25SecondTwelve
