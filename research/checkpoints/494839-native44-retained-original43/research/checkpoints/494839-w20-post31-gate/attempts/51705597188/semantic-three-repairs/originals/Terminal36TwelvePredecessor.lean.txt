import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.StationaryNineTail

/-! Original34/35 restrictions under actual36 header [13,17,12].
The five structural list/edge helpers are copied unchanged from reviewed8c206;
caps_edge_at is the accepted local capsB projection, copied from reviewed8fff.
The actual34 stationary zero-case rules out the only extra fourth17 branch.
All suffix inlets remain those of the same original rows.
SOURCE ONLY: compilation, official replay and endpoint audit remain pending. -/
namespace W20ScalarT240.Terminal36TwelvePredecessor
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

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact (List.all_eq_true.mp hc.2) t (List.mem_range.mpr ht)

private theorem phase35_twelve_inverse (a z c : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 35 [6,a,z] [13,17,12] c=true) :
    a=8 ∧ z=16 ∧ c=0 := by
  have out := stationary_output 35 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 7+(6+(a+(z+c)/10)/10)%10=13 at e0
  change a%10+(a+(z+c)/10)%10=17 at e1
  change (z+a/10)%10+(z+c)%10=12 at e2
  have hk : (z+c)/10≤1 := by omega
  have hj : (a+(z+c)/10)/10≤1 := by omega
  have hzero : (a+(z+c)/10)/10=0 := by
    have bits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e0
  have small : a+(z+c)/10<10 := by omega
  have asmall : a<10 := by omega
  rw [Nat.mod_eq_of_lt asmall,Nat.mod_eq_of_lt small] at e1
  have kbits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  have pair : a=8 ∧ (z+c)/10=1 := by
    rcases kbits with bit | bit
    · rw [bit] at e1
      omega
    · rw [bit] at e1
      exact ⟨by omega,bit⟩
  have hk1 : (z+c)/10=1 := pair.2
  rw [pair.1] at e2
  change z%10+(z+c)%10=12 at e2
  have zlarge : 10≤z := by
    by_contra h
    have hz9 : z=9 := by omega
    have hc1 : c=1 := by omega
    rw [hz9,hc1] at e2
    omega
  have lm : z%10=z-10 := by omega
  have hm : (z+c)%10=z+c-10 := by omega
  rw [lm,hm] at e2
  exact ⟨pair.1,by omega,by omega⟩

private theorem phase35_twelve_fourth (r c T : Nat)
    (hr0 : 8≤r) (hr : r≤18) (hc : c≤1)
    (he : partialEdgeB 35 [6,8,16,r] [13,17,12,T] c=true) :
    T=9 ∨ (T=17 ∧ r=8 ∧ c=0) ∨ T=18 := by
  have out := stationary_output 35 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 6+(16+(r+c)/10)%10=12 at e2
  change (r+1)%10+(r+c)%10=T at e3
  have hk : (r+c)/10≤1 := by omega
  have hzero : (r+c)/10=0 := by
    have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e2
  have rchoices : r=8 ∨ r=9 := by omega
  rcases rchoices with hr8 | hr9
  · rw [hr8] at e3
    have bits : c=0 ∨ c=1 := by omega
    rcases bits with hc0 | hc1
    · rw [hc0] at e3
      exact Or.inr (Or.inl ⟨by omega,hr8,hc0⟩)
    · rw [hc1] at e3
      exact Or.inr (Or.inr (by omega))
  · have hc0 : c=0 := by omega
    rw [hr9,hc0] at e3
    exact Or.inl (by omega)

private theorem phase34_sixteen_fourth (p q r c T : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (he : partialEdgeB 34 [1,p,q,r] [6,8,16,T] c=true) :
    (p=7 ∨ p=16) ∧ 8≤T ∧ (T=8 → q=18 ∧ r=9 ∧ c=0) := by
  have out := stationary_output 34 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change p%10+(1+(p+(q+(r+c)/10)/10)/10)%10=8 at e1
  change (q+p/10)%10+(p+(q+(r+c)/10)/10)%10=16 at e2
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
  have qdata : (q=9 ∧ p=7 ∧ (r+c)/10=0) ∨ q=18 := by
    rcases pchoices with hp7 | hp16
    · rw [hp7] at e2
      change q%10+(7+(q+(r+c)/10)/10)%10=16 at e2
      rcases jbits with bit | bit
      · simp [bit] at e2
        have hq9 : q=9 := by omega
        exact Or.inl ⟨hq9,hp7,by omega⟩
      · simp [bit] at e2
        exact Or.inr (by omega)
    · rw [hp16] at e2
      change (q+1)%10+(16+(q+(r+c)/10)/10)%10=16 at e2
      have qmod : (q+1)%10<10 := Nat.mod_lt _ (by decide)
      rcases jbits with bit | bit
      · simp [bit] at e2
        omega
      · simp [bit] at e2
        exact Or.inr (by omega)
  rcases qdata with ⟨hq9,hp7,hk0⟩ | hq18
  · rw [hq9,hp7,hk0] at e3
    change r%10+9=T at e3
    refine ⟨pchoices,by omega,?_⟩
    intro hT
    omega
  · rw [hq18] at e3
    have lowone : (18+p/10)/10=1 := by
      have hpdiv : p/10≤1 := by omega
      omega
    rw [lowone] at e3
    have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
    rcases bits with bit | bit
    · rw [bit] at e3
      change (r+1)%10+8=T at e3
      refine ⟨pchoices,by omega,?_⟩
      intro hT
      have hr9 : r=9 := by omega
      exact ⟨hq18,hr9,by omega⟩
    · rw [bit] at e3
      change (r+1)%10+9=T at e3
      refine ⟨pchoices,by omega,?_⟩
      intro hT
      omega

/-- Under the original36 header [13,17,12], its fourth coefficient is9 or18.
The additional raw value17 would force an impossible same34 stationary nine tail. -/
theorem caps_phase36_seventeen_twelve_fourth_domain
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h36 : (rows.getD (b+36) []).take 3=[13,17,12]) :
    (rows.getD (b+36) []).getD 3 0=9 ∨
      (rows.getD (b+36) []).getD 3 0=18 := by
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
  change (Q 36).take 3=[13,17,12] at h36
  change a 36 3=9 ∨ a 36 3=18
  have p35three : (Q 35).take 3=[6,a 35 1,a 35 2] := by
    have hh := three_prefix (Q 35) (by have := hlen 35 (by decide); omega)
    simpa only [head35] using hh
  have e35three := caps_window_partial_edge width rows hc b hb
    35 (by decide) 3 (by decide) hw3
  change partialEdgeB 35 ((Q 35).take 3) ((Q 36).take 3)
    (c 35 3)=true at e35three
  rw [p35three,h36] at e35three
  have g35three := partial_bounds 35 _ _ _ e35three
  obtain ⟨ha8,hz16,_⟩ := phase35_twelve_inverse (a 35 1) (a 35 2) (c 35 3)
    (g35three.1 _ (by simp)) (g35three.1 _ (by simp)) g35three.2 e35three
  have p35four : (Q 35).take 4=[6,8,16,a 35 3] := by
    rw [take_succ_getD (Q 35) 3 (by have := hlen 35 (by decide); omega),
      p35three,ha8,hz16] <;> rfl
  have p36four : (Q 36).take 4=[13,17,12,a 36 3] := by
    rw [take_succ_getD (Q 36) 3 (by have := hlen 36 (by decide); omega),h36] <;> rfl
  have p34four : (Q 34).take 4=[1,a 34 1,a 34 2,a 34 3] := by
    have hh := four_prefix (Q 34) (by have := hlen 34 (by decide); omega)
    simpa only [head34] using hh
  have e34four := caps_window_partial_edge width rows hc b hb
    34 (by decide) 4 (by decide) hw4
  change partialEdgeB 34 ((Q 34).take 4) ((Q 35).take 4)
    (c 34 4)=true at e34four
  rw [p34four,p35four] at e34four
  have g34four := partial_bounds 34 _ _ _ e34four
  have predecessor := phase34_sixteen_fourth
    (a 34 1) (a 34 2) (a 34 3) (c 34 4) (a 35 3)
    (g34four.1 _ (by simp)) (g34four.1 _ (by simp))
    (g34four.1 _ (by simp)) g34four.2 e34four
  have e35four := caps_window_partial_edge width rows hc b hb
    35 (by decide) 4 (by decide) hw4
  change partialEdgeB 35 ((Q 35).take 4) ((Q 36).take 4)
    (c 35 4)=true at e35four
  rw [p35four,p36four] at e35four
  have g35four := partial_bounds 35 _ _ _ e35four
  have cases := phase35_twelve_fourth (a 35 3) (c 35 4) (a 36 3)
    predecessor.2.1 (g35four.1 _ (by simp)) g35four.2 e35four
  rcases cases with h9 | ⟨_,hr8,htarget0⟩ | h18
  · exact Or.inl h9
  · exfalso
    obtain ⟨hq18,hr9,hhigh0⟩ := predecessor.2.2 hr8
    have lowone : lowCarry (b+34) (Q 34) 4=1 := by
      change (norm ((Q 34).take 4) (leftLow (b+34) (cut (b+34)))).2=1
      rw [p34four,hq18,hr9,ports.2.2.1]
      rcases predecessor.1 with hp | hp <;> rw [hp] <;> rfl
    have actualEdge := caps_edge_at width rows hc (b+34) (by omega)
    have next : (b+34+1)%240=b+35 := by omega
    rw [next] at actualEdge
    exact StationaryNineTail.stationary_nine_tail_impossible
      width (b+34) (b+35) (Q 34) (Q 35) 4 actualEdge
      ports.2.2.2.1 ports.2.2.2.2 (by decide) hw4 hr9 lowone hhigh0 htarget0
  · exact Or.inr h18

#print axioms caps_phase36_seventeen_twelve_fourth_domain
end W20ScalarT240.Terminal36TwelvePredecessor
