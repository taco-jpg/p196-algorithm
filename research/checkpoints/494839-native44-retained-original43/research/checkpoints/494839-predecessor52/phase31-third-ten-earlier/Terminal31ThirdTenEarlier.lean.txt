import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal31TenThirdBounds
import P196.W20ScalarT240.Terminal29ElevenThirdBound
import P196.W20ScalarT240.Terminal30ThirteenHistory
import P196.W20ScalarT240.Terminal28ThirdLowerBound

/-!
Actual31 third10 forces SAME30[15,4,6], SAME29[17,11,12]/H29(3)=1,
then exactly two necessary paired SAME28/27 histories. Both actual27
depth4 carry cases remain; the original28 depth4 carry is not fixed.
This is a necessary-history restriction, not an exclusion of third10.

Nine private helpers are exact credited6838 copies; digit_high_zero
is an exact511f copy; phase27_seven_inverse is an exact8e01 copy.
Four new scalar inverses and one original-row adapter are below.
SOURCE ONLY: independent review, compilation, replay and audit pending.
-/
namespace W20ScalarT240.Terminal31ThirdTenEarlier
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

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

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

private theorem phase28_head_seventeen (p k : Nat)
    (hp : p≤18) (hk : k≤1)
    (e : (p+1)%10+(9+(p+k)/10)%10=17) :
    p=7 := by
  have hj : (p+k)/10≤1 := by omega
  have bits : (p+k)/10=0 ∨ (p+k)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at e <;> omega

private theorem phase29_four_inverse (A B c T : Nat)
    (hA : A≤18) (hB : B≤18) (hc : c≤1)
    (he : partialEdgeB 29 [17,A,B] [15,4,T] c=true) :
    A=11 ∧ (B+c)/10=1 ∧ (B+1)%10+(B+c)%10=T := by
  have out := stationary_output 29 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 7+(17+(A+(B+c)/10)/10)%10=15 at e0
  change (A+1)%10+(A+(B+c)/10)%10=4 at e1
  change (B+(A+1)/10)%10+(B+c)%10=T at e2
  have hj : (B+c)/10≤1 := by omega
  have hm : (A+(B+c)/10)/10≤1 := by omega
  have outer : (A+(B+c)/10)/10=1 := by
    have bits : (A+(B+c)/10)/10=0 ∨ (A+(B+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have first := digit_high_one A ((B+c)/10) 4 hA hj outer (by decide) e1
  have pair : A=11 ∧ (B+c)/10=1 := by omega
  rw [pair.1] at e2
  change (B+1)%10+(B+c)%10=T at e2
  exact ⟨pair.1,pair.2,e2⟩

private theorem digit_high_zero (x c T : Nat)
    (hx : x≤18) (hc : c≤1) (hhigh : (x+c)/10=0) (hT : T≠9)
    (he : (x+1)%10+(x+c)%10=T) :
    x≤8 ∧ T=2*x+c+1 := by
  have small : x+c<10 := by omega
  have xne9 : x≠9 := by
    intro h9
    have hc0 : c=0 := by omega
    simp [h9,hc0] at he
    omega
  have plus : x+1<10 := by omega
  rw [Nat.mod_eq_of_lt plus,Nat.mod_eq_of_lt small] at he
  exact ⟨by omega,by omega⟩

private theorem phase27_seven_inverse (a z c q : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 27 [14,a,z] [9,7,q] c=true) :
    a=13 ∧ (z+c)/10=0 ∧ (z+1)%10+(z+c)%10=q := by
  have out := stationary_output 27 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 4+(14+(a+(z+c)/10)/10)%10=9 at e0
  change (a+1)%10+(a+(z+c)/10)%10=7 at e1
  change (z+(a+1)/10)%10+(z+c)%10=q at e2
  have hj : (z+c)/10≤1 := by omega
  have hm : (a+(z+c)/10)/10≤1 := by omega
  have outer : (a+(z+c)/10)/10=1 := by
    have bits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have first := digit_high_one a ((z+c)/10) 7 ha hj outer (by decide) e1
  have pair : a=13 ∧ (z+c)/10=0 := by omega
  rw [pair.1] at e2
  change (z+1)%10+(z+c)%10=q at e2
  exact ⟨pair.1,pair.2,e2⟩

private theorem phase30_ten_ten_domains (a z c : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 30 [15,a,z] [8,10,10] c=true) :
    (a=4 ∨ a=13) ∧ (z=6 ∨ z=15) := by
  have out := stationary_output 30 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change (a+1)%10+(15+(a+(z+c)/10)/10)%10=10 at e1
  change (z+(a+1)/10)%10+(a+(z+c)/10)%10=10 at e2
  have hj : (z+c)/10≤1 := by omega
  have hm : (a+(z+c)/10)/10≤1 := by omega
  have outer_bits : (a+(z+c)/10)/10=0 ∨
      (a+(z+c)/10)/10=1 := by omega
  have choices : a=4 ∨ a=13 := by
    rcases outer_bits with bit | bit <;> simp [bit] at e1 <;> omega
  refine ⟨choices,?_⟩
  have inner_bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases choices with ha4 | ha13
  · rw [ha4] at e2
    change z%10+(4+(z+c)/10)%10=10 at e2
    rcases inner_bits with bit | bit <;> simp [bit] at e2 <;> omega
  · rw [ha13] at e2
    change (z+1)%10+(13+(z+c)/10)%10=10 at e2
    rcases inner_bits with bit | bit <;> simp [bit] at e2 <;> omega

private theorem phase29_four_six_inverse (A B c : Nat)
    (hA : A≤18) (hB : B≤18) (hc : c≤1)
    (he : partialEdgeB 29 [17,A,B] [15,4,6] c=true) :
    A=11 ∧ B=12 ∧ c=1 := by
  have data := phase29_four_inverse A B c 6 hA hB hc he
  have digits := digit_high_one B c 6 hB hc data.2.1 (by decide) data.2.2
  exact ⟨data.1,by omega,by omega⟩

private theorem phase28_eleven_twelve_source (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1) (hq9 : 9≤q)
    (he : partialEdgeB 28 [9,p,q,r] [17,11,12] c=true) :
    p=7 ∧ q=13 ∧ (r=8 ∨ r=17) := by
  have out := moving_output 28 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change (p+1)%10+(9+(p+(q+(r+c)/10)/10)/10)%10=17 at e0
  change (q+(p+1)/10)%10+(p+(q+(r+c)/10)/10)%10=11 at e1
  change (r+(q+(p+1)/10)/10)%10+(q+(r+c)/10)%10=12 at e2
  have hk : (r+c)/10≤1 := by omega
  have hj : (q+(r+c)/10)/10≤1 := by omega
  have hp7 := phase28_head_seventeen p ((q+(r+c)/10)/10) hp hj e0
  rw [hp7] at e1 e2
  change q%10+(7+(q+(r+c)/10)/10)%10=11 at e1
  change (r+q/10)%10+(q+(r+c)/10)%10=12 at e2
  have outer_small : 7+(q+(r+c)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt outer_small] at e1
  have hq13 : q=13 := by
    have bits : (q+(r+c)/10)/10=0 ∨ (q+(r+c)/10)/10=1 := by omega
    rcases bits with bit | bit <;> rw [bit] at e1 <;> omega
  rw [hq13] at e2
  change (r+1)%10+(13+(r+c)/10)%10=12 at e2
  have choices : r=8 ∨ r=17 := by
    have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at e2 <;> omega
  exact ⟨hp7,hq13,choices⟩

private theorem phase27_thirteen_fourth_cases (w c R : Nat)
    (hw : w≤18) (hc : c≤1) (hR : R=8 ∨ R=17)
    (he : partialEdgeB 27 [14,13,6,w] [9,7,13,R] c=true) :
    (R=8 ∧ w=4 ∧ c=0) ∨ (R=17 ∧ w=8 ∧ c=1) := by
  have out := stationary_output 27 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 7+(6+(w+c)/10)%10=13 at e2
  change w%10+(w+c)%10=R at e3
  have hk : (w+c)/10≤1 := by omega
  have actual_zero : (w+c)/10=0 := by
    have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e2
  have small : w+c<10 := by omega
  rw [Nat.mod_eq_of_lt (show w<10 by omega),Nat.mod_eq_of_lt small] at e3
  rcases hR with h8 | h17
  · exact Or.inl ⟨h8,by omega,by omega⟩
  · exact Or.inr ⟨h17,by omega,by omega⟩

/-- Actual31 third10 fixes SAME30/29 and two paired SAME28/27 histories.
The original28 depth4 high carry is not fixed. -/
theorem caps_phase31_third_ten_earlier_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (hthird : (rows.getD (b+31) []).getD 2 0=10) :
    (rows.getD (b+30) []).take 3=[15,4,6] ∧
    (rows.getD (b+29) []).take 3=[17,11,12] ∧
    highCarry (b+29) (rows.getD (b+29) []) 3=1 ∧
    (((rows.getD (b+28) []).take 4=[9,7,13,8] ∧
      (rows.getD (b+27) []).take 4=[14,13,6,4] ∧
      highCarry (b+27) (rows.getD (b+27) []) 4=0) ∨
     ((rows.getD (b+28) []).take 4=[9,7,13,17] ∧
      (rows.getD (b+27) []).take 4=[14,13,6,8] ∧
      highCarry (b+27) (rows.getD (b+27) []) 4=1)) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 31 2=10 at hthird
  change (Q 30).take 3=[15,4,6] ∧
    (Q 29).take 3=[17,11,12] ∧ c 29 3=1 ∧
    (((Q 28).take 4=[9,7,13,8] ∧
      (Q 27).take 4=[14,13,6,4] ∧ c 27 4=0) ∨
     ((Q 28).take 4=[9,7,13,17] ∧
      (Q 27).take 4=[14,13,6,8] ∧ c 27 4=1))
  have bounds31 := Terminal31TenThirdBounds.caps_phase31_second_ten_third_bounds
    width rows hc b hb
  change a 31 1=10 ∧ 9≤a 31 2 ∧ a 31 2≤13 at bounds31
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hw4 : 4≤width := by omega
  have hlen (s : Nat) (hs : s≤31) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have earlier := caps_phase26_heads width rows hc (b+26) (by omega) (by omega)
  have head27 : a 27 0=14 := earlier.2
  have hhead (s : Nat) (hs0 : 28≤s) (hs1 : s≤31) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s) (by omega) (by omega)
  have ports :
      (leftRow (b+28)).getD (cut (b+28)%20) 0=9 ∧
      (leftRow (b+29)).getD (cut (b+29)%20) 0=17 ∧
      (leftRow (b+30)).getD (cut (b+30)%20) 0=15 ∧
      (leftRow (b+31)).getD (cut (b+31)%20) 0=8 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head28 := (hhead 28 (by decide) (by decide)).trans ports.1
  have head29 := (hhead 29 (by decide) (by decide)).trans ports.2.1
  have head30 := (hhead 30 (by decide) (by decide)).trans ports.2.2.1
  have head31 := (hhead 31 (by decide) (by decide)).trans ports.2.2.2
  have p31 : (Q 31).take 3=[8,10,10] := by
    have hh := three_prefix (Q 31) (by have := hlen 31 (by decide); omega)
    change (Q 31).take 3=[a 31 0,a 31 1,a 31 2] at hh
    simpa only [head31,bounds31.1,hthird] using hh
  have p30 : (Q 30).take 3=[15,a 30 1,a 30 2] := by
    have hh := three_prefix (Q 30) (by have := hlen 30 (by decide); omega)
    change (Q 30).take 3=[a 30 0,a 30 1,a 30 2] at hh
    simpa only [head30] using hh
  have e30 := caps_window_partial_edge width rows hc b hb
    30 (by decide) 3 (by decide) hw3
  change partialEdgeB 30 ((Q 30).take 3) ((Q 31).take 3) (c 30 3)=true at e30
  rw [p30,p31] at e30
  have g30 := partial_bounds 30 _ _ _ e30
  have cases30 := phase30_ten_ten_domains (a 30 1) (a 30 2) (c 30 3)
    (g30.1 _ (by simp)) (g30.1 _ (by simp)) g30.2 e30
  have pair30 : a 30 1=4 ∧ a 30 2=6 := by
    rcases cases30.1 with hfour | hthirteen
    · have upper := Terminal29ElevenThirdBound.caps_phase30_second_four_third_le_eight
        width rows hc b hb hfour
      change a 30 2≤8 at upper
      exact ⟨hfour,by omega⟩
    · have domain := Terminal30ThirteenHistory.caps_phase30_second_thirteen_third_domain
        width rows hc b hb hthirteen
      change a 30 2=9 ∨ a 30 2=18 at domain
      omega
  have exact30 : (Q 30).take 3=[15,4,6] := by
    rw [p30,pair30.1,pair30.2]
  have p29 : (Q 29).take 3=[17,a 29 1,a 29 2] := by
    have hh := three_prefix (Q 29) (by have := hlen 29 (by decide); omega)
    change (Q 29).take 3=[a 29 0,a 29 1,a 29 2] at hh
    simpa only [head29] using hh
  have e29 := caps_window_partial_edge width rows hc b hb
    29 (by decide) 3 (by decide) hw3
  change partialEdgeB 29 ((Q 29).take 3) ((Q 30).take 3) (c 29 3)=true at e29
  rw [p29,exact30] at e29
  have g29 := partial_bounds 29 _ _ _ e29
  have data29 := phase29_four_six_inverse (a 29 1) (a 29 2) (c 29 3)
    (g29.1 _ (by simp)) (g29.1 _ (by simp)) g29.2 e29
  have exact29 : (Q 29).take 3=[17,11,12] := by
    rw [p29,data29.1,data29.2.1]
  have p28 : (Q 28).take 4=[9,a 28 1,a 28 2,a 28 3] := by
    have hh := four_prefix (Q 28) (by have := hlen 28 (by decide); omega)
    change (Q 28).take 4=[a 28 0,a 28 1,a 28 2,a 28 3] at hh
    simpa only [head28] using hh
  have e28 := caps_window_partial_edge width rows hc b hb
    28 (by decide) 4 (by decide) hw4
  change partialEdgeB 28 ((Q 28).take 4) ((Q 29).take 3) (c 28 4)=true at e28
  rw [p28,exact29] at e28
  have g28 := partial_bounds 28 _ _ _ e28
  have lower28 := Terminal28ThirdLowerBound.caps_phase28_third_ge_nine
    width rows hc b hb
  change 9≤a 28 2 at lower28
  have data28 := phase28_eleven_twelve_source (a 28 1) (a 28 2) (a 28 3) (c 28 4)
    (g28.1 _ (by simp)) (g28.1 _ (by simp)) (g28.1 _ (by simp))
    g28.2 lower28 e28
  have exact28 : (Q 28).take 4=[9,7,13,a 28 3] := by
    rw [p28,data28.1,data28.2.1]
  have p28three : (Q 28).take 3=[9,7,13] := by
    have hh := congrArg (fun P : List Nat => P.take 3) exact28
    simpa only [List.take_take] using hh
  have p27three : (Q 27).take 3=[14,a 27 1,a 27 2] := by
    have hh := three_prefix (Q 27) (by have := hlen 27 (by decide); omega)
    change (Q 27).take 3=[a 27 0,a 27 1,a 27 2] at hh
    simpa only [head27] using hh
  have e27three := caps_window_partial_edge width rows hc b hb
    27 (by decide) 3 (by decide) hw3
  change partialEdgeB 27 ((Q 27).take 3) ((Q 28).take 3)
    (c 27 3)=true at e27three
  rw [p27three,p28three] at e27three
  have g27three := partial_bounds 27 _ _ _ e27three
  have data27 := phase27_seven_inverse (a 27 1) (a 27 2) (c 27 3) 13
    (g27three.1 _ (by simp)) (g27three.1 _ (by simp)) g27three.2 e27three
  have digits27 := digit_high_zero (a 27 2) (c 27 3) 13
    (g27three.1 _ (by simp)) g27three.2 data27.2.1 (by decide) data27.2.2
  have third27 : a 27 2=6 := by omega
  have p27four : (Q 27).take 4=[14,13,6,a 27 3] := by
    have hh := four_prefix (Q 27) (by have := hlen 27 (by decide); omega)
    change (Q 27).take 4=[a 27 0,a 27 1,a 27 2,a 27 3] at hh
    simpa only [head27,data27.1,third27] using hh
  have e27four := caps_window_partial_edge width rows hc b hb
    27 (by decide) 4 (by decide) hw4
  change partialEdgeB 27 ((Q 27).take 4) ((Q 28).take 4)
    (c 27 4)=true at e27four
  rw [p27four,exact28] at e27four
  have g27four := partial_bounds 27 _ _ _ e27four
  have cases27 := phase27_thirteen_fourth_cases (a 27 3) (c 27 4) (a 28 3)
    (g27four.1 _ (by simp)) g27four.2 data28.2.2 e27four
  refine ⟨exact30,exact29,data29.2.2,?_⟩
  rcases cases27 with ⟨h8,h4,hc0⟩ | ⟨h17,h8,hc1⟩
  · have final28 : (Q 28).take 4=[9,7,13,8] := by
      simpa only [h8] using exact28
    have final27 : (Q 27).take 4=[14,13,6,4] := by
      simpa only [h4] using p27four
    exact Or.inl ⟨final28,final27,hc0⟩
  · have final28 : (Q 28).take 4=[9,7,13,17] := by
      simpa only [h17] using exact28
    have final27 : (Q 27).take 4=[14,13,6,8] := by
      simpa only [h8] using p27four
    exact Or.inr ⟨final28,final27,hc1⟩

#print axioms caps_phase31_third_ten_earlier_history
end W20ScalarT240.Terminal31ThirdTenEarlier
