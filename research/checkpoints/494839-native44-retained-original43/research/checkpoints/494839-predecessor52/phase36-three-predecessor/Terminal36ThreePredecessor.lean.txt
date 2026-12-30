import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

/-! Two original34/35 restrictions on actual36 third3.
The five private list/edge helpers are copied unchanged from reviewed
Terminal43TenSevenFirstCut8cea. All inlets below are the suffix carries of
the same actual original rows. No D-family or chosen-carry premise is used.
SOURCE ONLY: compilation, official replay and endpoint audit remain pending. -/
namespace W20ScalarT240.Terminal36ThreePredecessor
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

private theorem phase35_three_inverse (a z c A : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1) (hA : A=8 ∨ A=17)
    (he : partialEdgeB 35 [6,a,z] [13,A,3] c=true) :
    (A=8 ∧ a=4 ∧ z=1 ∧ c=1) ∨ (A=17 ∧ a=8 ∧ z=11 ∧ c=1) := by
  have out := stationary_output 35 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 7+(6+(a+(z+c)/10)/10)%10=13 at e0
  change a%10+(a+(z+c)/10)%10=A at e1
  change (z+a/10)%10+(z+c)%10=3 at e2
  have hk : (z+c)/10≤1 := by omega
  have hj : (a+(z+c)/10)/10≤1 := by omega
  have hzero : (a+(z+c)/10)/10=0 := by
    have bits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e0
  have small : a+(z+c)/10<10 := by omega
  have asmall : a<10 := by omega
  have alow : a/10=0 := by omega
  rw [Nat.mod_eq_of_lt asmall,Nat.mod_eq_of_lt small] at e1
  rw [alow] at e2
  change z%10+(z+c)%10=3 at e2
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases bits with bit | bit
  · have zsmall : z+c<10 := by omega
    rw [Nat.mod_eq_of_lt (show z<10 by omega),Nat.mod_eq_of_lt zsmall] at e2
    rw [bit] at e1
    have hA8 : A=8 := by omega
    exact Or.inl ⟨hA8,by omega,by omega,by omega⟩
  · rw [bit] at e1
    have hA17 : A=17 := by omega
    have zlarge : 10≤z := by
      by_contra hh
      have hz9 : z=9 := by omega
      have hc1 : c=1 := by omega
      rw [hz9,hc1] at e2
      omega
    have zm : z%10=z-10 := by omega
    have zcm : (z+c)%10=z+c-10 := by omega
    rw [zm,zcm] at e2
    exact Or.inr ⟨hA17,by omega,by omega,by omega⟩

private theorem phase34_four_one_impossible (p q c : Nat)
    (hp : p≤18) (hq : q≤18) (hc : c≤1)
    (he : partialEdgeB 34 [1,p,q] [6,4,1] c=true) : False := by
  have out := stationary_output 34 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change p%10+(1+(p+(q+c)/10)/10)%10=4 at e1
  change (q+p/10)%10+(p+(q+c)/10)%10=1 at e2
  have hk : (q+c)/10≤1 := by omega
  have hj : (p+(q+c)/10)/10≤1 := by omega
  have pchoices : p=3 ∨ p=12 := by
    have bits : (p+(q+c)/10)/10=0 ∨ (p+(q+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · rw [bit] at e1
      change p%10+1=4 at e1
      exact Or.inl (by omega)
    · rw [bit] at e1
      change p%10+2=4 at e1
      exact Or.inr (by omega)
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases pchoices with hp3 | hp12
  · rw [hp3] at e2
    change q%10+(3+(q+c)/10)%10=1 at e2
    rcases bits with bit | bit <;> simp [bit] at e2 <;> omega
  · rw [hp12] at e2
    change (q+1)%10+(12+(q+c)/10)%10=1 at e2
    rcases bits with bit | bit <;> simp [bit] at e2 <;> omega

private theorem phase34_eight_eleven_fourth_bound (p q r c T : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (he : partialEdgeB 34 [1,p,q,r] [6,8,11,T] c=true) : T≤14 := by
  have out := stationary_output 34 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change p%10+(1+(p+(q+(r+c)/10)/10)/10)%10=8 at e1
  change (q+p/10)%10+(p+(q+(r+c)/10)/10)%10=11 at e2
  change (r+(q+p/10)/10)%10+(q+(r+c)/10)%10=T at e3
  have hk : (r+c)/10≤1 := by omega
  have hj : (q+(r+c)/10)/10≤1 := by omega
  have hi : (p+(q+(r+c)/10)/10)/10≤1 := by omega
  have pchoices : p=7 ∨ p=16 := by
    have bits : (p+(q+(r+c)/10)/10)/10=0 ∨
      (p+(q+(r+c)/10)/10)/10=1 := by omega
    rcases bits with bit | bit
    · rw [bit] at e1
      change p%10+1=8 at e1
      exact Or.inl (by omega)
    · rw [bit] at e1
      change p%10+2=8 at e1
      exact Or.inr (by omega)
  have jbits : (q+(r+c)/10)/10=0 ∨ (q+(r+c)/10)/10=1 := by omega
  have qchoices : q=4 ∨ q=13 := by
    rcases pchoices with hp7 | hp16
    · rw [hp7] at e2
      change q%10+(7+(q+(r+c)/10)/10)%10=11 at e2
      rcases jbits with bit | bit <;> simp [bit] at e2 <;> omega
    · rw [hp16] at e2
      change (q+1)%10+(16+(q+(r+c)/10)/10)%10=11 at e2
      rcases jbits with bit | bit <;> simp [bit] at e2 <;> omega
  have lowbound : (r+(q+p/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  have kbits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases qchoices with hq4 | hq13
  · rw [hq4] at e3 lowbound
    rcases kbits with bit | bit <;> simp [bit] at e3 <;> omega
  · rw [hq13] at e3 lowbound
    rcases kbits with bit | bit <;> simp [bit] at e3 <;> omega

private theorem phase35_seventeen_three_fourth_bound (z c T : Nat)
    (hz : z≤14) (hc : c≤1)
    (he : partialEdgeB 35 [6,8,11,z] [13,17,3,T] c=true) : T≤10 := by
  have out := stationary_output 35 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 1+(11+(z+c)/10)%10=3 at e2
  change (z+1)%10+(z+c)%10=T at e3
  have hk : (z+c)/10≤1 := by omega
  have hone : (z+c)/10=1 := by
    have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e2
    · exact bit
  by_cases hz9 : z=9
  · have hc1 : c=1 := by omega
    rw [hz9,hc1] at e3
    omega
  · have zlarge : 10≤z := by omega
    have lm : (z+1)%10=z+1-10 := by omega
    have hm : (z+c)%10=z+c-10 := by omega
    rw [lm,hm] at e3
    omega

private theorem caps_phase36_three_predecessor
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (A : Nat) (hA : A=8 ∨ A=17)
    (h36 : (rows.getD (b+36) []).take 3=[13,A,3]) :
    A=17 ∧ (rows.getD (b+35) []).take 3=[6,8,11] ∧
    highCarry (b+35) (rows.getD (b+35) []) 3=1 ∧
    (rows.getD (b+35) []).getD 3 0≤14 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hw3 : 3≤width := by omega
  have hlen (s : Nat) (hs : s≤36) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead (s : Nat) (hs0 : 34≤s) (hs1 : s≤35) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_eq_bulk_outside_exceptions width rows hc (b+s)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have ports :
      (leftRow (b+34)).getD (cut (b+34)%20) 0=1 ∧
      (leftRow (b+35)).getD (cut (b+35)%20) 0=6 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head34 := (hhead 34 (by decide) (by decide)).trans ports.1
  have head35 := (hhead 35 (by decide) (by decide)).trans ports.2
  change (Q 36).take 3=[13,A,3] at h36
  have p35three : (Q 35).take 3=[6,a 35 1,a 35 2] := by
    have hh := three_prefix (Q 35) (by have := hlen 35 (by decide); omega)
    simpa only [head35] using hh
  have p35four : (Q 35).take 4=[6,a 35 1,a 35 2,a 35 3] := by
    rw [take_succ_getD (Q 35) 3 (by have := hlen 35 (by decide); omega),p35three] <;> rfl
  have p34three : (Q 34).take 3=[1,a 34 1,a 34 2] := by
    have hh := three_prefix (Q 34) (by have := hlen 34 (by decide); omega)
    simpa only [head34] using hh
  have p34four : (Q 34).take 4=[1,a 34 1,a 34 2,a 34 3] := by
    rw [take_succ_getD (Q 34) 3 (by have := hlen 34 (by decide); omega),p34three] <;> rfl
  have e35three := caps_window_partial_edge width rows hc b hb
    35 (by decide) 3 (by decide) hw3
  change partialEdgeB 35 ((Q 35).take 3) ((Q 36).take 3) (c 35 3)=true at e35three
  rw [p35three,h36] at e35three
  have g35 := partial_bounds 35 _ _ _ e35three
  have cases35 := phase35_three_inverse (a 35 1) (a 35 2) (c 35 3) A
    (g35.1 _ (by simp)) (g35.1 _ (by simp)) g35.2 hA e35three
  have e34three := caps_window_partial_edge width rows hc b hb
    34 (by decide) 3 (by decide) hw3
  change partialEdgeB 34 ((Q 34).take 3) ((Q 35).take 3) (c 34 3)=true at e34three
  rw [p34three,p35three] at e34three
  have g34three := partial_bounds 34 _ _ _ e34three
  rcases cases35 with ⟨_,ha4,hz1,_⟩ | ⟨hA17,ha8,hz11,hc1⟩
  · exfalso
    rw [ha4,hz1] at e34three
    exact phase34_four_one_impossible (a 34 1) (a 34 2) (c 34 3)
      (g34three.1 _ (by simp)) (g34three.1 _ (by simp)) g34three.2 e34three
  · have e34four := caps_window_partial_edge width rows hc b hb
      34 (by decide) 4 (by decide) hw4
    change partialEdgeB 34 ((Q 34).take 4) ((Q 35).take 4) (c 34 4)=true at e34four
    rw [p34four,p35four,ha8,hz11] at e34four
    have g34four := partial_bounds 34 _ _ _ e34four
    have upper := phase34_eight_eleven_fourth_bound
      (a 34 1) (a 34 2) (a 34 3) (c 34 4) (a 35 3)
      (g34four.1 _ (by simp)) (g34four.1 _ (by simp))
      (g34four.1 _ (by simp)) g34four.2 e34four
    refine ⟨hA17,?_,hc1,upper⟩
    simpa only [ha8,hz11] using p35three

/-- No original36 row can have the three-prefix [13,8,3], independently
at each original offset. The obstruction uses its same34/35 predecessors. -/
theorem caps_phase36_prefix_ne_thirteen_eight_three
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+36) []).take 3≠[13,8,3] := by
  intro h36
  have impossible := (caps_phase36_three_predecessor width rows hc b hb
    8 (Or.inl rfl) h36).1
  omega

/-- Under the other third-three header, the actual36 fourth coefficient is
at most10. No earlier carry or D-family premise is supplied independently. -/
theorem caps_phase36_seventeen_three_fourth_le_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h36 : (rows.getD (b+36) []).take 3=[13,17,3]) :
    (rows.getD (b+36) []).getD 3 0≤10 := by
  obtain ⟨_,h35,_,hupper⟩ :=
    caps_phase36_three_predecessor width rows hc b hb 17 (Or.inr rfl) h36
  let Q35 := rows.getD (b+35) []
  let Q36 := rows.getD (b+36) []
  let z := Q35.getD 3 0
  let T := Q36.getD 3 0
  have hw6 := caps_width_six width rows hc
  have len35 : Q35.length=width :=
    (caps_head_data width rows hc (b+35) (by omega)).source_length
  have len36 : Q36.length=width :=
    (caps_head_data width rows hc (b+36) (by omega)).source_length
  have p35four : Q35.take 4=[6,8,11,z] := by
    rw [take_succ_getD Q35 3 (by omega),h35] <;> rfl
  have p36four : Q36.take 4=[13,17,3,T] := by
    rw [take_succ_getD Q36 3 (by omega),h36] <;> rfl
  have ee := caps_window_partial_edge width rows hc b hb
    35 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 35 (Q35.take 4) (Q36.take 4)
    (highCarry (b+35) Q35 4)=true at ee
  rw [p35four,p36four] at ee
  exact phase35_seventeen_three_fourth_bound z (highCarry (b+35) Q35 4) T
    hupper (partial_bounds 35 _ _ _ ee).2 ee

#print axioms caps_phase36_prefix_ne_thirteen_eight_three
#print axioms caps_phase36_seventeen_three_fourth_le_ten
end W20ScalarT240.Terminal36ThreePredecessor
