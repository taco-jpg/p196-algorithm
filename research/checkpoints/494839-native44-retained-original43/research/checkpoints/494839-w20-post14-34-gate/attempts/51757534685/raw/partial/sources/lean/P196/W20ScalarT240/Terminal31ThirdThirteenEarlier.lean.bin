import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal31TenThirdBounds
import P196.W20ScalarT240.Terminal29ElevenThirdBound
import P196.W20ScalarT240.Terminal30ThirteenHistory

/-!
Actual31 third13 fixes SAME30[15,13,18], SAME29[17,16,8]/H29(3)=1,
SAME28[9,7,18,9]/H28(4)=0 and SAME27[14,13,8,9]/H27(4)=1.
The candidate original27 fourth14 is excluded by its SAME26 edge.
Clock27 is0: this result makes no clock1 stationary-nine inference
and does not claim exclusion of the retained actual31 third13.

Ten private declarations are exact credited511f7e5c copies:
stationary_output, moving_output, partial_bounds, take_succ_getD,
three_prefix, four_prefix, digit_high_zero, phase28_head_seventeen,
phase28_sixteen_eight_ports, phase28_sixteen_eight_source.
digit_high_one and phase27_seven_inverse are exact8e01b1bb copies.
All research imports are source-reviewed and canonical-pending.
SOURCE ONLY: independent review, compilation, replay and audit pending.
-/
namespace W20ScalarT240.Terminal31ThirdThirteenEarlier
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

private theorem phase28_head_seventeen (p k : Nat)
    (hp : p≤18) (hk : k≤1)
    (e : (p+1)%10+(9+(p+k)/10)%10=17) :
    p=7 := by
  have hj : (p+k)/10≤1 := by omega
  have bits : (p+k)/10=0 ∨ (p+k)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at e <;> omega

private theorem phase28_sixteen_eight_ports (q r c : Nat)
    (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (e1 : q%10+(7+(q+(r+c)/10)/10)%10=16)
    (e2 : (r+q/10)%10+(q+(r+c)/10)%10=8) :
    q=18 ∧ r=9 ∧ c=0 := by
  have hj : (r+c)/10≤1 := by omega
  have hm : (q+(r+c)/10)/10≤1 := by omega
  have outer_small : 7+(q+(r+c)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt outer_small] at e1
  have outer_bits : (q+(r+c)/10)/10=0 ∨
      (q+(r+c)/10)/10=1 := by omega
  have qs : q=9 ∨ q=18 := by
    rcases outer_bits with bit | bit <;> rw [bit] at e1 <;> omega
  have inner_bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases qs with hq9 | hq18
  · rw [hq9] at e1 e2
    have actual_zero : (r+c)/10=0 := by
      rcases inner_bits with bit | bit
      · exact bit
      · simp [bit] at e1
    exfalso
    simp [actual_zero] at e2 <;> omega
  · rw [hq18] at e2
    rcases inner_bits with bit | bit
    · simp [bit] at e2
      have hr9 : r=9 := by omega
      exact ⟨hq18,hr9,by omega⟩
    · exfalso
      simp [bit] at e2 <;> omega

private theorem phase28_sixteen_eight_source (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (he : partialEdgeB 28 [9,p,q,r] [17,16,8] c=true) :
    p=7 ∧ q=18 ∧ r=9 ∧ c=0 := by
  have out := moving_output 28 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change (p+1)%10+(9+(p+(q+(r+c)/10)/10)/10)%10=17 at e0
  have hj : (r+c)/10≤1 := by omega
  have hm : (q+(r+c)/10)/10≤1 := by omega
  have hp7 := phase28_head_seventeen p ((q+(r+c)/10)/10) hp hm e0
  rw [hp7] at e1 e2
  change q%10+(7+(q+(r+c)/10)/10)%10=16 at e1
  change (r+q/10)%10+(q+(r+c)/10)%10=8 at e2
  exact ⟨hp7,phase28_sixteen_eight_ports q r c hq hr hc e1 e2⟩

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


private theorem phase30_ten_thirteen_cases (a z c : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 30 [15,a,z] [8,10,13] c=true) :
    (a=4 ∧ (z=9 ∨ z=18)) ∨ (a=13 ∧ z=18) := by
  have out := stationary_output 30 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change (a+1)%10+(15+(a+(z+c)/10)/10)%10=10 at e1
  change (z+(a+1)/10)%10+(a+(z+c)/10)%10=13 at e2
  have hj : (z+c)/10≤1 := by omega
  have hm : (a+(z+c)/10)/10≤1 := by omega
  have outer_bits : (a+(z+c)/10)/10=0 ∨
      (a+(z+c)/10)/10=1 := by omega
  have choices : a=4 ∨ a=13 := by
    rcases outer_bits with bit | bit <;> simp [bit] at e1 <;> omega
  have inner_bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases choices with ha4 | ha13
  · left
    refine ⟨ha4,?_⟩
    rw [ha4] at e2
    change z%10+(4+(z+c)/10)%10=13 at e2
    rcases inner_bits with bit | bit
    · simp [bit] at e2
      exact Or.inl (by omega)
    · simp [bit] at e2
      have zs : z=8 ∨ z=18 := by omega
      rcases zs with hz8 | hz18
      · rw [hz8] at bit
        omega
      · exact Or.inr hz18
  · right
    refine ⟨ha13,?_⟩
    rw [ha13] at e2
    change (z+1)%10+(13+(z+c)/10)%10=13 at e2
    rcases inner_bits with bit | bit
    · simp [bit] at e2
      have low : (z+1)%10<10 := Nat.mod_lt _ (by decide)
      omega
    · simp [bit] at e2
      have zs : z=8 ∨ z=18 := by omega
      rcases zs with hz8 | hz18
      · rw [hz8] at bit
        omega
      · exact hz18

private theorem phase27_eighteen_nine_fourth (w c : Nat)
    (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 27 [14,13,8,w] [9,7,18,9] c=true) :
    (w=9 ∨ w=14) ∧ c=1 := by
  have out := stationary_output 27 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 9+(8+(w+c)/10)%10=18 at e2
  change w%10+(w+c)%10=9 at e3
  have hj : (w+c)/10≤1 := by omega
  have actual_one : (w+c)/10=1 := by
    have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e2
    · exact bit
  have large_sum : 10≤w+c := by omega
  by_cases hw9 : w=9
  · exact ⟨Or.inl hw9,by omega⟩
  · have large : 10≤w := by omega
    have low : w%10=w-10 := by omega
    have high : (w+c)%10=w+c-10 := by omega
    rw [low,high] at e3
    exact ⟨Or.inr (by omega),by omega⟩

private theorem phase26_thirteen_eight_fourth_upper (a z w c T : Nat)
    (ha : a≤18) (hz : z≤18) (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 26 [17,a,z,w] [14,13,8,T] c=true) :
    T≤13 := by
  have out := stationary_output 26 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change (a+1)%10+(17+(a+(z+(w+c)/10)/10)/10)%10=13 at e1
  change (z+(a+1)/10)%10+(a+(z+(w+c)/10)/10)%10=8 at e2
  change (w+(z+(a+1)/10)/10)%10+(z+(w+c)/10)%10=T at e3
  have hk : (w+c)/10≤1 := by omega
  have hj : (z+(w+c)/10)/10≤1 := by omega
  have hm : (a+(z+(w+c)/10)/10)/10≤1 := by omega
  have outer_bits : (a+(z+(w+c)/10)/10)/10=0 ∨
      (a+(z+(w+c)/10)/10)/10=1 := by omega
  have choices : a=5 ∨ a=14 := by
    rcases outer_bits with bit | bit <;> simp [bit] at e1 <;> omega
  have middle_bits : (z+(w+c)/10)/10=0 ∨ (z+(w+c)/10)/10=1 := by omega
  have inner_bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  have zs : z=3 ∨ z=12 := by
    rcases choices with ha5 | ha14
    · rw [ha5] at e2
      change z%10+(5+(z+(w+c)/10)/10)%10=8 at e2
      rcases middle_bits with bit | bit
      · simp [bit] at e2
        rcases inner_bits with kb | kb <;> rw [kb] at bit <;> omega
      · simp [bit] at e2
        rcases inner_bits with kb | kb <;> rw [kb] at bit <;> omega
    · rw [ha14] at e2
      change (z+1)%10+(14+(z+(w+c)/10)/10)%10=8 at e2
      rcases middle_bits with bit | bit
      · simp [bit] at e2
        rcases inner_bits with kb | kb <;> rw [kb] at bit <;> omega
      · simp [bit] at e2
        rcases inner_bits with kb | kb <;> rw [kb] at bit <;> omega
  have high : (z+(w+c)/10)%10≤4 := by
    rcases zs with hz3 | hz12
    · rw [hz3]
      rcases inner_bits with bit | bit <;> simp [bit]
    · rw [hz12]
      rcases inner_bits with bit | bit <;> simp [bit]
  have low : (w+(z+(a+1)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  omega

/-- Actual31 third13 determines the following SAME-row earlier
history. Original27 has clock0; no stationary-nine contradiction is
claimed for its retained fourth9/high-carry1 branch. -/
theorem caps_phase31_third_thirteen_earlier_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (hthird : (rows.getD (b+31) []).getD 2 0=13) :
    (rows.getD (b+30) []).take 3=[15,13,18] ∧
    (rows.getD (b+29) []).take 3=[17,16,8] ∧
    highCarry (b+29) (rows.getD (b+29) []) 3=1 ∧
    (rows.getD (b+28) []).take 4=[9,7,18,9] ∧
    highCarry (b+28) (rows.getD (b+28) []) 4=0 ∧
    (rows.getD (b+27) []).take 4=[14,13,8,9] ∧
    highCarry (b+27) (rows.getD (b+27) []) 4=1 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 31 2=13 at hthird
  change (Q 30).take 3=[15,13,18] ∧
    (Q 29).take 3=[17,16,8] ∧ c 29 3=1 ∧
    (Q 28).take 4=[9,7,18,9] ∧ c 28 4=0 ∧
    (Q 27).take 4=[14,13,8,9] ∧ c 27 4=1
  have bounds31 := Terminal31TenThirdBounds.caps_phase31_second_ten_third_bounds
    width rows hc b hb
  change a 31 1=10 ∧ 9≤a 31 2 ∧ a 31 2≤13 at bounds31
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hw4 : 4≤width := by omega
  have hlen (s : Nat) (hs : s≤31) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have earlier := caps_phase26_heads width rows hc (b+26) (by omega) (by omega)
  have head26 : a 26 0=17 := earlier.1
  have head27 : a 27 0=14 := earlier.2
  have hhead (s : Nat) (hs0 : 28≤s) (hs1 : s≤31) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s) (by omega) (by omega)
  have ports :
      (leftRow (b+28)).getD (cut (b+28)%20) 0=9 ∧
      (leftRow (b+30)).getD (cut (b+30)%20) 0=15 ∧
      (leftRow (b+31)).getD (cut (b+31)%20) 0=8 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head28 := (hhead 28 (by decide) (by decide)).trans ports.1
  have head30 := (hhead 30 (by decide) (by decide)).trans ports.2.1
  have head31 := (hhead 31 (by decide) (by decide)).trans ports.2.2
  have p31 : (Q 31).take 3=[8,10,13] := by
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
  have cases30 := phase30_ten_thirteen_cases (a 30 1) (a 30 2) (c 30 3)
    (g30.1 _ (by simp)) (g30.1 _ (by simp)) g30.2 e30
  have pair30 : a 30 1=13 ∧ a 30 2=18 := by
    rcases cases30 with hfour | hthirteen
    · have bound := Terminal29ElevenThirdBound.caps_phase30_second_four_third_le_eight
        width rows hc b hb hfour.1
      change a 30 2≤8 at bound
      rcases hfour.2 with hz9 | hz18 <;> omega
    · exact hthirteen
  have exact30 : (Q 30).take 3=[15,13,18] := by
    rw [p30,pair30.1,pair30.2]
  have history29 := Terminal30ThirteenHistory.caps_phase30_second_thirteen_history
    width rows hc b hb pair30.1
  have actual29 : (Q 29).take 3=[17,16,8] ∧ c 29 3=1 := by
    rcases history29 with hnine | heighteen
    · have bad : a 30 2=9 := hnine.1
      omega
    · exact ⟨heighteen.2.1,heighteen.2.2⟩
  have p28 : (Q 28).take 4=[9,a 28 1,a 28 2,a 28 3] := by
    have hh := four_prefix (Q 28) (by have := hlen 28 (by decide); omega)
    change (Q 28).take 4=[a 28 0,a 28 1,a 28 2,a 28 3] at hh
    simpa only [head28] using hh
  have e28 := caps_window_partial_edge width rows hc b hb
    28 (by decide) 4 (by decide) hw4
  change partialEdgeB 28 ((Q 28).take 4) ((Q 29).take 3) (c 28 4)=true at e28
  rw [p28,actual29.1] at e28
  have g28 := partial_bounds 28 _ _ _ e28
  have data28 := phase28_sixteen_eight_source (a 28 1) (a 28 2) (a 28 3) (c 28 4)
    (g28.1 _ (by simp)) (g28.1 _ (by simp)) (g28.1 _ (by simp)) g28.2 e28
  have exact28 : (Q 28).take 4=[9,7,18,9] := by
    rw [p28,data28.1,data28.2.1,data28.2.2.1]
  have p28three : (Q 28).take 3=[9,7,18] := by
    have hh := congrArg (fun P : List Nat => P.take 3) exact28
    simpa only [List.take_take] using hh
  have p27three : (Q 27).take 3=[14,a 27 1,a 27 2] := by
    have hh := three_prefix (Q 27) (by have := hlen 27 (by decide); omega)
    change (Q 27).take 3=[a 27 0,a 27 1,a 27 2] at hh
    simpa only [head27] using hh
  have e27three := caps_window_partial_edge width rows hc b hb
    27 (by decide) 3 (by decide) hw3
  change partialEdgeB 27 ((Q 27).take 3) ((Q 28).take 3) (c 27 3)=true at e27three
  rw [p27three,p28three] at e27three
  have g27three := partial_bounds 27 _ _ _ e27three
  have data27 := phase27_seven_inverse (a 27 1) (a 27 2) (c 27 3) 18
    (g27three.1 _ (by simp)) (g27three.1 _ (by simp)) g27three.2 e27three
  have digits27 := digit_high_zero (a 27 2) (c 27 3) 18
    (g27three.1 _ (by simp)) g27three.2 data27.2.1 (by decide) data27.2.2
  have third27 : a 27 2=8 := by omega
  have p27four : (Q 27).take 4=[14,13,8,a 27 3] := by
    have hh := four_prefix (Q 27) (by have := hlen 27 (by decide); omega)
    change (Q 27).take 4=[a 27 0,a 27 1,a 27 2,a 27 3] at hh
    simpa only [head27,data27.1,third27] using hh
  have e27four := caps_window_partial_edge width rows hc b hb
    27 (by decide) 4 (by decide) hw4
  change partialEdgeB 27 ((Q 27).take 4) ((Q 28).take 4) (c 27 4)=true at e27four
  rw [p27four,exact28] at e27four
  have g27four := partial_bounds 27 _ _ _ e27four
  have cases27 := phase27_eighteen_nine_fourth (a 27 3) (c 27 4)
    (g27four.1 _ (by simp)) g27four.2 e27four
  have p26four : (Q 26).take 4=[17,a 26 1,a 26 2,a 26 3] := by
    have hh := four_prefix (Q 26) (by have := hlen 26 (by decide); omega)
    change (Q 26).take 4=[a 26 0,a 26 1,a 26 2,a 26 3] at hh
    simpa only [head26] using hh
  have e26four := caps_window_partial_edge width rows hc b hb
    26 (by decide) 4 (by decide) hw4
  change partialEdgeB 26 ((Q 26).take 4) ((Q 27).take 4) (c 26 4)=true at e26four
  rw [p26four,p27four] at e26four
  have g26four := partial_bounds 26 _ _ _ e26four
  have bound27 := phase26_thirteen_eight_fourth_upper
    (a 26 1) (a 26 2) (a 26 3) (c 26 4) (a 27 3)
    (g26four.1 _ (by simp)) (g26four.1 _ (by simp))
    (g26four.1 _ (by simp)) g26four.2 e26four
  have fourth27 : a 27 3=9 := by
    rcases cases27.1 with hnine | hfourteen
    · exact hnine
    · omega
  have exact27 : (Q 27).take 4=[14,13,8,9] := by
    rw [p27four,fourth27]
  exact ⟨exact30,actual29.1,actual29.2,exact28,data28.2.2.2,exact27,cases27.2⟩

#print axioms caps_phase31_third_thirteen_earlier_history
end W20ScalarT240.Terminal31ThirdThirteenEarlier
