import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.MovingNineTail

/-! Original34 prefix [1,16,13] is incompatible with its SAME32/33 history.
The five list/stationary-edge helpers are copied unchanged from reviewed
Terminal36ThreePredecessor8c206; moving_output is copied from8cea and
caps_edge_at from8fff. Only accepted theorem modules are imported.
All suffix inlets in the actual adapter are the original-row carries.
SOURCE ONLY: compilation, official replay and endpoint audit remain pending. -/
namespace W20ScalarT240.Terminal34SixteenThirteenCut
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

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t=1) (he : partialEdgeB t Q Z c=true) :
    (partialRaw t Q c).drop 1=Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2

private theorem phase33_sixteen_thirteen_inverse (a z c : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 33 [10,a,z] [1,16,13] c=true) :
    a=7 ∧ z=16 ∧ c=1 := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 1+(10+(a+(z+c)/10)/10)%10=1 at e0
  change (a+1)%10+(a+(z+c)/10)%10=16 at e1
  change (z+(a+1)/10)%10+(z+c)%10=13 at e2
  have hk : (z+c)/10≤1 := by omega
  have hj : (a+(z+c)/10)/10≤1 := by omega
  have hzero : (a+(z+c)/10)/10=0 := by
    have bits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e0
  have small : a+(z+c)/10<10 := by omega
  have asmall : a<10 := by omega
  rw [Nat.mod_eq_of_lt small] at e1
  have anine : a≠9 := by
    intro h
    simp [h] at e1
    omega
  have aplus : a+1<10 := by omega
  rw [Nat.mod_eq_of_lt aplus] at e1
  have pair : a=7 ∧ (z+c)/10=1 := by
    have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
    rcases bits with bit | bit
    · omega
    · exact ⟨by omega,bit⟩
  rw [pair.1] at e2
  change z%10+(z+c)%10=13 at e2
  have zlarge : 10≤z := by
    by_cases hh : 10≤z
    · exact hh
    · have hz9 : z=9 := by omega
      have hc1 : c=1 := by omega
      rw [hz9,hc1] at e2
      omega
  have zm : z%10=z-10 := by omega
  have zcm : (z+c)%10=z+c-10 := by omega
  rw [zm,zcm] at e2
  exact ⟨pair.1,by omega,by omega⟩

private theorem phase32_seven_sixteen_source (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (he : partialEdgeB 32 [18,p,q,r] [10,7,16] c=true) :
    (p=1 ∨ p=10) ∧ q=6 ∧ r=9 ∧ c=1 := by
  have out := moving_output 32 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change (p+1)%10+(18+(p+(q+(r+c)/10)/10)/10)%10=10 at e0
  change (q+(p+1)/10)%10+(p+(q+(r+c)/10)/10)%10=7 at e1
  change (r+(q+(p+1)/10)/10)%10+(q+(r+c)/10)%10=16 at e2
  have hk : (r+c)/10≤1 := by omega
  have hj : (q+(r+c)/10)/10≤1 := by omega
  have hm : (p+(q+(r+c)/10)/10)/10≤1 := by omega
  have pchoices : p=1 ∨ p=10 := by
    have bits : (p+(q+(r+c)/10)/10)/10=0 ∨
      (p+(q+(r+c)/10)/10)/10=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at e0 <;> omega
  have qchoices : q=6 ∨ q=15 := by
    have bits : (q+(r+c)/10)/10=0 ∨ (q+(r+c)/10)/10=1 := by omega
    rcases pchoices with rfl | rfl <;>
      rcases bits with bit | bit <;> simp [bit] at e1 <;> omega
  have kbits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases qchoices with hq6 | hq15
  · have low : (q+(p+1)/10)/10=0 := by
      have hpbit : (p+1)/10≤1 := by omega
      omega
    rw [low,hq6] at e2
    change r%10+(6+(r+c)/10)%10=16 at e2
    have last : r=9 ∧ c=1 := by
      rcases kbits with bit | bit
      · simp [bit] at e2
        omega
      · simp [bit] at e2
        exact ⟨by omega,by omega⟩
    exact ⟨pchoices,hq6,last.1,last.2⟩
  · have low : (q+(p+1)/10)/10=1 := by
      have hpbit : (p+1)/10≤1 := by omega
      omega
    rw [low,hq15] at e2
    change (r+1)%10+(15+(r+c)/10)%10=16 at e2
    rcases kbits with bit | bit <;> simp [bit] at e2 <;> omega

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact (List.all_eq_true.mp hc.2) t (List.mem_range.mpr ht)

/-- The original34 prefix [1,16,13] is impossible at each independent lap.
Its actual32 predecessor would have the forbidden dual nine tail at depth4. -/
theorem caps_phase34_prefix_ne_sixteen_thirteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+34) []).take 3≠[1,16,13] := by
  intro h34
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hw3 : 3≤width := by omega
  have hlen (s : Nat) (hs : s≤34) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead (s : Nat) (hs0 : 32≤s) (hs1 : s≤33) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_eq_bulk_outside_exceptions width rows hc (b+s)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have ports :
      (leftRow (b+32)).getD (cut (b+32)%20) 0=18 ∧
      (leftRow (b+33)).getD (cut (b+33)%20) 0=10 ∧
      leftLow (b+32) (cut (b+32))=0 ∧
      clock (b+32)=1 ∧ advance (b+32)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head32 := (hhead 32 (by decide) (by decide)).trans ports.1
  have head33 := (hhead 33 (by decide) (by decide)).trans ports.2.1
  change (Q 34).take 3=[1,16,13] at h34
  have p33three : (Q 33).take 3=[10,a 33 1,a 33 2] := by
    have hh := three_prefix (Q 33) (by have := hlen 33 (by decide); omega)
    change (Q 33).take 3=[a 33 0,a 33 1,a 33 2] at hh
    simpa only [head33] using hh
  have e33three := caps_window_partial_edge width rows hc b hb
    33 (by decide) 3 (by decide) hw3
  change partialEdgeB 33 ((Q 33).take 3) ((Q 34).take 3)
    (c 33 3)=true at e33three
  rw [p33three,h34] at e33three
  have g33three := partial_bounds 33 _ _ _ e33three
  have source33 := phase33_sixteen_thirteen_inverse
    (a 33 1) (a 33 2) (c 33 3)
    (g33three.1 _ (by simp)) (g33three.1 _ (by simp))
    g33three.2 e33three
  have exact33 : (Q 33).take 3=[10,7,16] := by
    simpa only [source33.1,source33.2.1] using p33three
  have p32four : (Q 32).take 4=[18,a 32 1,a 32 2,a 32 3] := by
    have hh := four_prefix (Q 32) (by have := hlen 32 (by decide); omega)
    change (Q 32).take 4=[a 32 0,a 32 1,a 32 2,a 32 3] at hh
    simpa only [head32] using hh
  have e32four := caps_window_partial_edge width rows hc b hb
    32 (by decide) 4 (by decide) hw4
  change partialEdgeB 32 ((Q 32).take 4) ((Q 33).take 3)
    (c 32 4)=true at e32four
  rw [p32four,exact33] at e32four
  have g32four := partial_bounds 32 _ _ _ e32four
  obtain ⟨pchoices,hq6,hr9,hc1⟩ :=
    phase32_seven_sixteen_source (a 32 1) (a 32 2) (a 32 3) (c 32 4)
      (g32four.1 _ (by simp)) (g32four.1 _ (by simp))
      (g32four.1 _ (by simp)) g32four.2 e32four
  have lowzero : lowCarry (b+32) (Q 32) 4=0 := by
    change (norm ((Q 32).take 4) (leftLow (b+32) (cut (b+32)))).2=0
    rw [p32four,hq6,hr9,ports.2.2.1]
    rcases pchoices with hp | hp <;> rw [hp] <;> rfl
  have actualEdge := caps_edge_at width rows hc (b+32) (by omega)
  have next : (b+32+1)%240=b+33 := by omega
  rw [next] at actualEdge
  exact MovingNineTail.moving_nine_tail_dual_impossible
    width (b+32) (b+33) (Q 32) (Q 33) 4 actualEdge
    ports.2.2.2.1 ports.2.2.2.2 (by decide) hw4 hr9 lowzero hc1 source33.2.2

#print axioms caps_phase34_prefix_ne_sixteen_thirteen
end W20ScalarT240.Terminal34SixteenThirteenCut
