import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

/-! Original32 second coordinate is exactly1.
The SAME28 moving edge bounds second29 by17. The alternative second32=10
would force second31=15, second30=18 and second29=18, a contradiction.
All rows and inward carries come from the original caps. No offset80
scalar periodicity or freely selected predecessor is assumed.
SOURCE ONLY: compilation, canonical replay and endpoint audit pending. -/
namespace W20ScalarT240.Terminal32SecondOne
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

private theorem two_prefix (Q : List Nat) (hQ : 2≤Q.length) :
    Q.take 2=[Q.getD 0 0,Q.getD 1 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  rw [h2,h1] <;> rfl

private theorem phase28_next_second_le_seventeen (a z c T : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 28 [9,a,z] [17,T] c=true) :
    T≤17 := by
  have out := moving_output 28 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change (a+1)%10+(9+(a+(z+c)/10)/10)%10=17 at e0
  change (z+(a+1)/10)%10+(a+(z+c)/10)%10=T at e1
  have hk : (z+c)/10≤1 := by omega
  have hj : (a+(z+c)/10)/10≤1 := by omega
  have outer : (a+(z+c)/10)/10=0 := by
    have bits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e0 <;> omega
  have small : a+(z+c)/10<10 := by omega
  have ha7 : a=7 := by
    rw [outer] at e0
    omega
  rw [ha7] at e1
  change z%10+(7+(z+c)/10)%10=T at e1
  rw [Nat.mod_eq_of_lt (show 7+(z+c)/10<10 by omega)] at e1
  omega

private theorem phase29_eighteen_inverse (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : partialEdgeB 29 [17,a] [15,18] c=true) :
    a=18 := by
  have out := stationary_output 29 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change 7+(17+(a+c)/10)%10=15 at e0
  change (a+1)%10+(a+c)%10=18 at e1
  have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
  have outer : (a+c)/10=1 := by
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have large : 10≤a+c := by omega
  have anine : a≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    simp [h9,hc1] at e1
  have alarge : 10≤a := by omega
  have low : (a+1)%10=a-9 := by omega
  have high : (a+c)%10=a+c-10 := by omega
  rw [low,high] at e1
  omega

private theorem phase30_fifteen_inverse (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : partialEdgeB 30 [15,a] [8,15] c=true) :
    a=18 := by
  have out := stationary_output 30 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change (a+1)%10+(15+(a+c)/10)%10=15 at e1
  have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at e1 <;> omega

private theorem phase31_ten_inverse (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : partialEdgeB 31 [8,a] [18,10] c=true) :
    a=15 := by
  have out := stationary_output 31 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change 9+(8+(a+c)/10)%10=18 at e0
  change a%10+(a+c)%10=10 at e1
  have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
  have outer : (a+c)/10=1 := by
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have large : 10≤a+c := by omega
  have anine : a≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    simp [h9,hc1] at e1
  have alarge : 10≤a := by omega
  have low : a%10=a-10 := by omega
  have high : (a+c)%10=a+c-10 := by omega
  rw [low,high] at e1
  omega

private theorem phase32_second_domain (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : partialEdgeB 32 [18,a] [10] c=true) :
    a=1 ∨ a=10 := by
  have out := moving_output 32 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  change (a+1)%10+(18+(a+c)/10)%10=10 at e0
  have bits : (a+c)/10=0 ∨ (a+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at e0 <;> omega

/-- Original caps force the actual second32 coefficient to1, independently
at each original lap, through the SAME28/29/30/31/32/33 physical history. -/
theorem caps_phase32_second_eq_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+32) []).getD 1 0=1 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 32 1=1
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hw2 : 2≤width := by omega
  have hlen (s : Nat) (hs : s≤33) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead (s : Nat) (hs0 : 28≤s) (hs1 : s≤33) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_eq_bulk_outside_exceptions width rows hc (b+s)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have ports :
      (leftRow (b+28)).getD (cut (b+28)%20) 0=9 ∧
      (leftRow (b+29)).getD (cut (b+29)%20) 0=17 ∧
      (leftRow (b+30)).getD (cut (b+30)%20) 0=15 ∧
      (leftRow (b+31)).getD (cut (b+31)%20) 0=8 ∧
      (leftRow (b+32)).getD (cut (b+32)%20) 0=18 ∧
      (leftRow (b+33)).getD (cut (b+33)%20) 0=10 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head28 := (hhead 28 (by decide) (by decide)).trans ports.1
  have head29 := (hhead 29 (by decide) (by decide)).trans ports.2.1
  have head30 := (hhead 30 (by decide) (by decide)).trans ports.2.2.1
  have head31 := (hhead 31 (by decide) (by decide)).trans ports.2.2.2.1
  have head32 := (hhead 32 (by decide) (by decide)).trans ports.2.2.2.2.1
  have head33 := (hhead 33 (by decide) (by decide)).trans ports.2.2.2.2.2
  have p28two : (Q 28).take 2=[9,a 28 1] := by
    have hh := two_prefix (Q 28) (by have := hlen 28 (by decide); omega)
    change (Q 28).take 2=[a 28 0,a 28 1] at hh
    simpa only [head28] using hh
  have p28three : (Q 28).take 3=[9,a 28 1,a 28 2] := by
    rw [take_succ_getD (Q 28) 2 (by have := hlen 28 (by decide); omega),
      p28two] <;> rfl
  have p29two : (Q 29).take 2=[17,a 29 1] := by
    have hh := two_prefix (Q 29) (by have := hlen 29 (by decide); omega)
    change (Q 29).take 2=[a 29 0,a 29 1] at hh
    simpa only [head29] using hh
  have p30two : (Q 30).take 2=[15,a 30 1] := by
    have hh := two_prefix (Q 30) (by have := hlen 30 (by decide); omega)
    change (Q 30).take 2=[a 30 0,a 30 1] at hh
    simpa only [head30] using hh
  have p31two : (Q 31).take 2=[8,a 31 1] := by
    have hh := two_prefix (Q 31) (by have := hlen 31 (by decide); omega)
    change (Q 31).take 2=[a 31 0,a 31 1] at hh
    simpa only [head31] using hh
  have p32two : (Q 32).take 2=[18,a 32 1] := by
    have hh := two_prefix (Q 32) (by have := hlen 32 (by decide); omega)
    change (Q 32).take 2=[a 32 0,a 32 1] at hh
    simpa only [head32] using hh
  have p33one : (Q 33).take 1=[10] := by
    have hh := take_succ_getD (Q 33) 0 (by have := hlen 33 (by decide); omega)
    change (Q 33).take 1=(Q 33).take 0++[a 33 0] at hh
    simpa only [List.take_zero,List.nil_append,head33] using hh
  have e28 := caps_window_partial_edge width rows hc b hb
    28 (by decide) 3 (by decide) hw3
  change partialEdgeB 28 ((Q 28).take 3) ((Q 29).take 2)
    (c 28 3)=true at e28
  rw [p28three,p29two] at e28
  have g28 := partial_bounds 28 _ _ _ e28
  have upper29 := phase28_next_second_le_seventeen
    (a 28 1) (a 28 2) (c 28 3) (a 29 1)
    (g28.1 _ (by simp)) (g28.1 _ (by simp)) g28.2 e28
  have e29 := caps_window_partial_edge width rows hc b hb
    29 (by decide) 2 (by decide) hw2
  change partialEdgeB 29 ((Q 29).take 2) ((Q 30).take 2)
    (c 29 2)=true at e29
  rw [p29two,p30two] at e29
  have g29 := partial_bounds 29 _ _ _ e29
  have e30 := caps_window_partial_edge width rows hc b hb
    30 (by decide) 2 (by decide) hw2
  change partialEdgeB 30 ((Q 30).take 2) ((Q 31).take 2)
    (c 30 2)=true at e30
  rw [p30two,p31two] at e30
  have g30 := partial_bounds 30 _ _ _ e30
  have e31 := caps_window_partial_edge width rows hc b hb
    31 (by decide) 2 (by decide) hw2
  change partialEdgeB 31 ((Q 31).take 2) ((Q 32).take 2)
    (c 31 2)=true at e31
  rw [p31two,p32two] at e31
  have g31 := partial_bounds 31 _ _ _ e31
  have e32 := caps_window_partial_edge width rows hc b hb
    32 (by decide) 2 (by decide) hw2
  change partialEdgeB 32 ((Q 32).take 2) ((Q 33).take 1)
    (c 32 2)=true at e32
  rw [p32two,p33one] at e32
  have g32 := partial_bounds 32 _ _ _ e32
  have choices := phase32_second_domain (a 32 1) (c 32 2)
    (g32.1 _ (by simp)) g32.2 e32
  rcases choices with ha1 | ha10
  · exact ha1
  · have earlier31 := phase31_ten_inverse (a 31 1) (c 31 2)
      (g31.1 _ (by simp)) g31.2 (by simpa only [ha10] using e31)
    have earlier30 := phase30_fifteen_inverse (a 30 1) (c 30 2)
      (g30.1 _ (by simp)) g30.2 (by simpa only [earlier31] using e30)
    have earlier29 := phase29_eighteen_inverse (a 29 1) (c 29 2)
      (g29.1 _ (by simp)) g29.2 (by simpa only [earlier30] using e29)
    omega

#print axioms caps_phase32_second_eq_one
end W20ScalarT240.Terminal32SecondOne
