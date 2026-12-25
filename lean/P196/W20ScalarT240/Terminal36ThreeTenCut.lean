import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.StationaryNineTail

/-! Exclude the original36 prefix [13,17,3,10] through the same original34/35
rows. Six private structural/inverse helpers are copied unchanged from reviewed
Terminal36ThreePredecessor8c206. The local caps_edge_at is the existing capsB
projection used in accepted Terminal49OneBack and reviewed8fff.
The only tail application is the accepted stationary dual on original34,
with the SAME target35 depth-four carry. No D-family premise is required.
SOURCE ONLY: compilation, official replay and endpoint audit remain pending. -/
namespace W20ScalarT240.Terminal36ThreeTenCut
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

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact (List.all_eq_true.mp hc.2) t (List.mem_range.mpr ht)

private theorem phase35_fourteen_of_ten (r c : Nat)
    (hr : r≤18) (hc : c≤1)
    (he : partialEdgeB 35 [6,8,11,r] [13,17,3,10] c=true) :
    r=14 ∧ c=1 := by
  have out := stationary_output 35 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 1+(11+(r+c)/10)%10=3 at e2
  change (r+1)%10+(r+c)%10=10 at e3
  have hk : (r+c)/10≤1 := by omega
  have hone : (r+c)/10=1 := by
    have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e2
    · exact bit
  have rlarge : 10≤r := by
    by_contra h
    have hr9 : r=9 := by omega
    have hc1 : c=1 := by omega
    rw [hr9,hc1] at e3
    omega
  have lm : (r+1)%10=r+1-10 := by omega
  have hm : (r+c)%10=r+c-10 := by omega
  rw [lm,hm] at e3
  exact ⟨by omega,by omega⟩

private theorem phase34_fourteen_source (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (he : partialEdgeB 34 [1,p,q,r] [6,8,11,14] c=true) :
    (p=7 ∨ p=16) ∧ q=4 ∧ r=9 ∧ c=1 := by
  have out := stationary_output 34 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change p%10+(1+(p+(q+(r+c)/10)/10)/10)%10=8 at e1
  change (q+p/10)%10+(p+(q+(r+c)/10)/10)%10=11 at e2
  change (r+(q+p/10)/10)%10+(q+(r+c)/10)%10=14 at e3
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
  have kbits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  have pdiv : p/10≤1 := by omega
  have rmod : r%10<10 := Nat.mod_lt _ (by decide)
  rcases qchoices with hq4 | hq13
  · rw [hq4] at e3
    have lowzero : (4+p/10)/10=0 := by omega
    rw [lowzero] at e3
    change r%10+(4+(r+c)/10)%10=14 at e3
    rcases kbits with bit | bit
    · simp [bit] at e3
      omega
    · simp [bit] at e3
      have hr9 : r=9 := by omega
      exact ⟨pchoices,hq4,hr9,by omega⟩
  · rw [hq13] at e3
    have lowbound : (r+(13+p/10)/10)%10<10 := Nat.mod_lt _ (by decide)
    rcases kbits with bit | bit <;> simp [bit] at e3 <;> omega

/-- The original36 four-prefix [13,17,3,10] is impossible. Its same34/35
predecessors force the accepted stationary dual nine-tail obstruction at depth4. -/
theorem caps_phase36_prefix_ne_seventeen_three_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+36) []).take 4≠[13,17,3,10] := by
  intro h36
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
      (leftRow (b+35)).getD (cut (b+35)%20) 0=6 ∧
      leftLow (b+34) (cut (b+34))=0 ∧
      clock (b+34)=1 ∧ advance (b+34)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head34 := (hhead 34 (by decide) (by decide)).trans ports.1
  have head35 := (hhead 35 (by decide) (by decide)).trans ports.2.1
  change (Q 36).take 4=[13,17,3,10] at h36
  have h36three : (Q 36).take 3=[13,17,3] := by
    have hh := congrArg (fun P : List Nat => P.take 3) h36
    simpa using hh
  have p35three : (Q 35).take 3=[6,a 35 1,a 35 2] := by
    have hh := three_prefix (Q 35) (by have := hlen 35 (by decide); omega)
    simpa only [head35] using hh
  have e35three := caps_window_partial_edge width rows hc b hb
    35 (by decide) 3 (by decide) hw3
  change partialEdgeB 35 ((Q 35).take 3) ((Q 36).take 3)
    (c 35 3)=true at e35three
  rw [p35three,h36three] at e35three
  have g35three := partial_bounds 35 _ _ _ e35three
  have alternatives := phase35_three_inverse (a 35 1) (a 35 2)
    (c 35 3) 17 (g35three.1 _ (by simp)) (g35three.1 _ (by simp))
    g35three.2 (Or.inr rfl) e35three
  have source35 : a 35 1=8 ∧ a 35 2=11 := by
    rcases alternatives with ⟨bad,_,_,_⟩ | ⟨_,h1,h2,_⟩
    · omega
    · exact ⟨h1,h2⟩
  have p35four : (Q 35).take 4=[6,8,11,a 35 3] := by
    rw [take_succ_getD (Q 35) 3 (by have := hlen 35 (by decide); omega),
      p35three,source35.1,source35.2] <;> rfl
  have e35four := caps_window_partial_edge width rows hc b hb
    35 (by decide) 4 (by decide) hw4
  change partialEdgeB 35 ((Q 35).take 4) ((Q 36).take 4)
    (c 35 4)=true at e35four
  rw [p35four,h36] at e35four
  have g35four := partial_bounds 35 _ _ _ e35four
  have last35 := phase35_fourteen_of_ten (a 35 3) (c 35 4)
    (g35four.1 _ (by simp)) g35four.2 e35four
  have exact35 : (Q 35).take 4=[6,8,11,14] := by
    simpa only [last35.1] using p35four
  have p34four : (Q 34).take 4=[1,a 34 1,a 34 2,a 34 3] := by
    have hh := four_prefix (Q 34) (by have := hlen 34 (by decide); omega)
    simpa only [head34] using hh
  have e34four := caps_window_partial_edge width rows hc b hb
    34 (by decide) 4 (by decide) hw4
  change partialEdgeB 34 ((Q 34).take 4) ((Q 35).take 4)
    (c 34 4)=true at e34four
  rw [p34four,exact35] at e34four
  have g34four := partial_bounds 34 _ _ _ e34four
  obtain ⟨pchoices,hq4,hr9,hc1⟩ :=
    phase34_fourteen_source (a 34 1) (a 34 2) (a 34 3) (c 34 4)
      (g34four.1 _ (by simp)) (g34four.1 _ (by simp))
      (g34four.1 _ (by simp)) g34four.2 e34four
  have lowzero : lowCarry (b+34) (Q 34) 4=0 := by
    change (norm ((Q 34).take 4) (leftLow (b+34) (cut (b+34)))).2=0
    rw [p34four,hq4,hr9,ports.2.2.1]
    rcases pchoices with hp | hp <;> rw [hp] <;> rfl
  have actualEdge := caps_edge_at width rows hc (b+34) (by omega)
  have next : (b+34+1)%240=b+35 := by omega
  rw [next] at actualEdge
  exact StationaryNineTail.stationary_nine_tail_dual_impossible
    width (b+34) (b+35) (Q 34) (Q 35) 4 actualEdge
    ports.2.2.2.1 ports.2.2.2.2 (by decide) hw4 hr9 lowzero hc1 last35.2

#print axioms caps_phase36_prefix_ne_seventeen_three_ten
end W20ScalarT240.Terminal36ThreeTenCut
