import P196.W20ScalarT240.Terminal40ZeroThird
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthFive
import P196.W20ScalarT240.JointPhysical

/-! Original phase43 second12 fixes its preceding second-cell chain.
Private physical/list helpers and phase41/40 equations are credited exact
copies from Terminal43TenSixHistory (source04e5a291), where they are private.
No C5/D premise. SOURCE ONLY: canonical verification remains pending. -/
namespace W20ScalarT240.Terminal43TwelveHistory
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t ≠ 1) (he : partialEdgeB t Q Z c = true) :
    partialRaw t Q c = Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t = 1) (he : partialEdgeB t Q Z c = true) :
    (partialRaw t Q c).drop 1 = Z := by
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
  rw [take_succ_getD Q 1 (by omega),take_succ_getD Q 0 (by omega)] <;> rfl

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem phase41_second_double (a c out : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : partialEdgeB 41 [2,a] [4,out] c=true) :
    a<10 ∧ out=2*a+c := by
  have hout := stationary_output 41 [2,a] [4,out] c (by decide) he
  have h0 := congrArg (fun P : List Nat => P.getD 0 0) hout
  have h1 := congrArg (fun P : List Nat => P.getD 1 0) hout
  change 2+(2+(a+c)/10)%10=4 at h0
  change a%10+(a+c)%10=out at h1
  have hbit : (a+c)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 2+(a+c)/10<10 by omega)] at h0
  have hsmall : a+c<10 := by omega
  rw [Nat.mod_eq_of_lt (show a<10 by omega),Nat.mod_eq_of_lt hsmall] at h1
  exact ⟨by omega,by omega⟩

private theorem phase40_second_zero_and_third (a z c out : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 40 [2,a,z] [2,out] c=true) :
    a=0 ∧ (z≤7 → z=out) := by
  have hout := moving_output 40 [2,a,z] [2,out] c (by decide) he
  have h0 := congrArg (fun P : List Nat => P.getD 0 0) hout
  have h1 := congrArg (fun P : List Nat => P.getD 1 0) hout
  change a%10+(2+(a+(z+c)/10)/10)%10=2 at h0
  change (z+a/10)%10+(a+(z+c)/10)%10=out at h1
  have h2 : (z+c)/10≤1 := by omega
  have h1bit : (a+(z+c)/10)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 2+(a+(z+c)/10)/10<10 by omega)] at h0
  have h10 : (a+(z+c)/10)/10=0 := by omega
  have ha9 : a<10 := by omega
  rw [Nat.mod_eq_of_lt ha9] at h0
  have ha0 : a=0 := by omega
  rw [ha0] at h1
  change z%10+((z+c)/10)%10=out at h1
  refine ⟨ha0,?_⟩
  intro hz7
  have hzc : z+c<10 := by omega
  rw [Nat.div_eq_of_lt hzc,Nat.mod_eq_of_lt (show z<10 by omega)] at h1
  omega

private theorem phase42_second_twelve_choices (a c : Nat)
    (ha : a≤18) (hc : c≤1)
    (he : partialEdgeB 42 [4,a] [11,12] c=true) :
    a=8 ∨ a=17 := by
  have hout := stationary_output 42 [4,a] [11,12] c (by decide) he
  have h1 := congrArg (fun P : List Nat => P.getD 1 0) hout
  change a%10+(4+(a+c)/10)%10=12 at h1
  have hbit : (a+c)/10≤1 := by omega
  rw [Nat.mod_eq_of_lt (show 4+(a+c)/10<10 by omega)] at h1
  omega

/-- Original phase43 second12 forces the unique earlier second-cell chain. -/
theorem caps_phase43_second_twelve_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43second12 : (rows.getD (b+43) []).getD 1 0=12) :
    (rows.getD (b+40) []).take 3=[2,0,4] ∧
    (rows.getD (b+41) []).getD 1 0=4 ∧
    highCarry (b+41) (rows.getD (b+41) []) 2=0 ∧
    (rows.getD (b+42) []).getD 1 0=8 := by
  let Q (j : Nat) := rows.getD (b+j) []
  let a (j : Nat) := (Q j).getD 1 0
  let z (j : Nat) := (Q j).getD 2 0
  let c (j k : Nat) := highCarry (b+j) (Q j) k
  change a 43=12 at h43second12
  have hw5 := caps_width_five width rows hc
  have hw2 : 2≤width := by omega
  have hw3 : 3≤width := by omega
  have hlen (j : Nat) (hj : j≤43) : (Q j).length=width :=
    (caps_head_data width rows hc (b+j) (by omega)).source_length
  have hhead (j : Nat) (hj0 : 40≤j) (hj1 : j≤43) :
      (Q j).getD 0 0=(leftRow (b+j)).getD (cut (b+j)%20) 0 :=
    caps_head_eq_bulk_outside_exceptions width rows hc (b+j)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have ports :
      (leftRow (b+40)).getD (cut (b+40)%20) 0=2 ∧
      (leftRow (b+41)).getD (cut (b+41)%20) 0=2 ∧
      (leftRow (b+42)).getD (cut (b+42)%20) 0=4 ∧
      (leftRow (b+43)).getD (cut (b+43)%20) 0=11 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have h40 := (hhead 40 (by decide) (by decide)).trans ports.1
  have h41 := (hhead 41 (by decide) (by decide)).trans ports.2.1
  have h42 := (hhead 42 (by decide) (by decide)).trans ports.2.2.1
  have h43 := (hhead 43 (by decide) (by decide)).trans ports.2.2.2
  have p2 (j h : Nat) (hj : j≤43) (hh : (Q j).getD 0 0=h) :
      (Q j).take 2=[h,a j] := by
    have hp := two_prefix (Q j) (by have := hlen j hj; omega)
    change (Q j).take 2=[(Q j).getD 0 0,a j] at hp
    rw [hh] at hp
    exact hp
  have p3 (j h : Nat) (hj : j≤43) (hh : (Q j).getD 0 0=h) :
      (Q j).take 3=[h,a j,z j] := by
    have hp := three_prefix (Q j) (by have := hlen j hj; omega)
    change (Q j).take 3=[(Q j).getD 0 0,a j,z j] at hp
    rw [hh] at hp
    exact hp
  have e42 := caps_window_partial_edge width rows hc b hb
    42 (by decide) 2 (by decide) hw2
  change partialEdgeB 42 ((Q 42).take 2) ((Q 43).take 2) (c 42 2)=true at e42
  rw [p2 42 4 (by decide) h42,p2 43 11 (by decide) h43,h43second12] at e42
  have g42 := partial_bounds 42 _ _ _ e42
  have choices42 := phase42_second_twelve_choices (a 42) (c 42 2)
    (g42.1 _ (by simp)) g42.2 e42
  have e41 := caps_window_partial_edge width rows hc b hb
    41 (by decide) 2 (by decide) hw2
  change partialEdgeB 41 ((Q 41).take 2) ((Q 42).take 2) (c 41 2)=true at e41
  rw [p2 41 2 (by decide) h41,p2 42 4 (by decide) h42] at e41
  have g41 := partial_bounds 41 _ _ _ e41
  have double41 := phase41_second_double (a 41) (c 41 2) (a 42)
    (g41.1 _ (by simp)) g41.2 e41
  have e40 := caps_window_partial_edge width rows hc b hb
    40 (by decide) 3 (by decide) hw3
  change partialEdgeB 40 ((Q 40).take 3) ((Q 41).take 2) (c 40 3)=true at e40
  rw [p3 40 2 (by decide) h40,p2 41 2 (by decide) h41] at e40
  have g40 := partial_bounds 40 _ _ _ e40
  obtain ⟨ha400,hz40eq⟩ := phase40_second_zero_and_third
    (a 40) (z 40) (c 40 3) (a 41)
    (g40.1 _ (by simp)) (g40.1 _ (by simp)) g40.2 e40
  have small40 := Terminal40ZeroThird.caps_phase40_second_zero_third_le_seven
    width rows hc b hb ha400
  change z 40≤7 at small40
  have same40 : z 40=a 41 := hz40eq small40
  have ha428 : a 42=8 := by
    rcases choices42 with h8 | h17
    · exact h8
    · have := g41.2
      omega
  have ha414 : a 41=4 := by have := g41.2; omega
  have hc412 : c 41 2=0 := by have := g41.2; omega
  have hz404 : z 40=4 := same40.trans ha414
  have exact40 : (Q 40).take 3=[2,0,4] := by
    simpa only [ha400,hz404] using p3 40 2 (by decide) h40
  exact ⟨exact40,ha414,hc412,ha428⟩

#print axioms caps_phase43_second_twelve_history
end W20ScalarT240.Terminal43TwelveHistory
