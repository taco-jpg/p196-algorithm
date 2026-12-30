import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal29SixteenEightZeroCut

/-!
Original30 second13 retains exactly two necessary SAME29/30
third-coordinate correlations. The coefficient9/zero-inlet wrap is
kept: it emits original30 third9. The other retained case has
original29 third8 with actual inlet1, emitting original30 third18.

Nine private declarations are copied byte-for-byte from reviewed
Terminal31EightTenElevenThirteenCut
blob041f3246cf3dca058fab48c9ac6458c0352df73e:
stationary_output, moving_output, partial_bounds, take_succ_getD,
three_prefix, four_prefix, digit_high_one, phase28_head_seventeen,
and phase28_sixteen_third_lower. No theorem from that module is imported.
The two new scalar adapters use the original equations and the same
bounded-quotient method. The direct new29 dependency has source review
PASS but remains uncompiled and unreplayed. All other imports are accepted.
SOURCE ONLY: compilation, official replay, and endpoint audits pending.
-/
namespace W20ScalarT240.Terminal30ThirteenHistory
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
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

private theorem phase28_sixteen_third_lower (q r k B : Nat)
    (hq : q≤18) (hr : r≤18) (hk : k≤1)
    (e1 : q%10+(7+(q+(r+k)/10)/10)%10=16)
    (e2 : (r+q/10)%10+(q+(r+k)/10)%10=B) :
    8≤B := by
  have hj : (r+k)/10≤1 := by omega
  have hm : (q+(r+k)/10)/10≤1 := by omega
  have outer_small : 7+(q+(r+k)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt outer_small] at e1
  have outer_bits : (q+(r+k)/10)/10=0 ∨
      (q+(r+k)/10)/10=1 := by omega
  have qs : q=9 ∨ q=18 := by
    rcases outer_bits with bit | bit <;> rw [bit] at e1 <;> omega
  have inner_bits : (r+k)/10=0 ∨ (r+k)/10=1 := by omega
  rcases qs with hq9 | hq18
  · rw [hq9] at e1 e2
    have actual_zero : (r+k)/10=0 := by
      rcases inner_bits with bit | bit
      · exact bit
      · simp [bit] at e1
    simp [actual_zero] at e2
    omega
  · rw [hq18] at e2
    rcases inner_bits with bit | bit <;> simp [bit] at e2 <;> omega

private theorem phase29_thirteen_source (a z c T : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 29 [17,a,z] [15,13,T] c=true) :
    a=16 ∧ z+c<10 ∧ T=(z+1)%10+(z+c)%10 := by
  have out := stationary_output 29 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 7+(17+(a+(z+c)/10)/10)%10=15 at e0
  change (a+1)%10+(a+(z+c)/10)%10=13 at e1
  change (z+(a+1)/10)%10+(z+c)%10=T at e2
  have hj : (z+c)/10≤1 := by omega
  have hm : (a+(z+c)/10)/10≤1 := by omega
  have outer : (a+(z+c)/10)/10=1 := by
    have bits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have first := digit_high_one a ((z+c)/10) 13 ha hj outer (by decide) e1
  have pair : a=16 ∧ (z+c)/10=0 := by omega
  rw [pair.1] at e2
  change (z+1)%10+(z+c)%10=T at e2
  exact ⟨pair.1,by omega,e2.symm⟩

private theorem phase28_sixteen_target_lower (p q r c B : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (he : partialEdgeB 28 [9,p,q,r] [17,16,B] c=true) :
    8≤B := by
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
  change (r+q/10)%10+(q+(r+c)/10)%10=B at e2
  exact phase28_sixteen_third_lower q r c B hq hr hc e1 e2

/-- Original30 second13 determines two necessary SAME29/30
third-coordinate histories, including the coefficient9 wrap. -/
theorem caps_phase30_second_thirteen_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (hsecond : (rows.getD (b+30) []).getD 1 0=13) :
    ((rows.getD (b+30) []).getD 2 0=9 ∧
      (rows.getD (b+29) []).take 3=[17,16,9] ∧
      highCarry (b+29) (rows.getD (b+29) []) 3=0) ∨
    ((rows.getD (b+30) []).getD 2 0=18 ∧
      (rows.getD (b+29) []).take 3=[17,16,8] ∧
      highCarry (b+29) (rows.getD (b+29) []) 3=1) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 30 1=13 at hsecond
  change (a 30 2=9 ∧ (Q 29).take 3=[17,16,9] ∧ c 29 3=0) ∨
    (a 30 2=18 ∧ (Q 29).take 3=[17,16,8] ∧ c 29 3=1)
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hw4 : 4≤width := by omega
  have hlen (s : Nat) (hs : s≤30) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead (s : Nat) (hs0 : 28≤s) (hs1 : s≤30) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_eq_bulk_outside_exceptions width rows hc (b+s)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have heads :
      (leftRow (b+28)).getD (cut (b+28)%20) 0=9 ∧
      (leftRow (b+29)).getD (cut (b+29)%20) 0=17 ∧
      (leftRow (b+30)).getD (cut (b+30)%20) 0=15 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head28 := (hhead 28 (by decide) (by decide)).trans heads.1
  have head29 := (hhead 29 (by decide) (by decide)).trans heads.2.1
  have head30 := (hhead 30 (by decide) (by decide)).trans heads.2.2
  have p30 : (Q 30).take 3=[15,13,a 30 2] := by
    have h := three_prefix (Q 30) (by have := hlen 30 (by decide); omega)
    change (Q 30).take 3=[a 30 0,a 30 1,a 30 2] at h
    simpa only [head30,hsecond] using h
  have p29 : (Q 29).take 3=[17,a 29 1,a 29 2] := by
    have h := three_prefix (Q 29) (by have := hlen 29 (by decide); omega)
    change (Q 29).take 3=[a 29 0,a 29 1,a 29 2] at h
    simpa only [head29] using h
  have e29 := caps_window_partial_edge width rows hc b hb
    29 (by decide) 3 (by decide) hw3
  change partialEdgeB 29 ((Q 29).take 3) ((Q 30).take 3) (c 29 3)=true at e29
  rw [p29,p30] at e29
  have g29 := partial_bounds 29 _ _ _ e29
  have data := phase29_thirteen_source (a 29 1) (a 29 2) (c 29 3) (a 30 2)
    (g29.1 _ (by simp)) (g29.1 _ (by simp)) g29.2 e29
  have p29sixteen : (Q 29).take 3=[17,16,a 29 2] := by
    rw [p29,data.1]
  have p28 : (Q 28).take 4=[9,a 28 1,a 28 2,a 28 3] := by
    have h := four_prefix (Q 28) (by have := hlen 28 (by decide); omega)
    change (Q 28).take 4=[a 28 0,a 28 1,a 28 2,a 28 3] at h
    simpa only [head28] using h
  have e28 := caps_window_partial_edge width rows hc b hb
    28 (by decide) 4 (by decide) hw4
  change partialEdgeB 28 ((Q 28).take 4) ((Q 29).take 3) (c 28 4)=true at e28
  rw [p28,p29sixteen] at e28
  have g28 := partial_bounds 28 _ _ _ e28
  have lower := phase28_sixteen_target_lower (a 28 1) (a 28 2) (a 28 3) (c 28 4) (a 29 2)
    (g28.1 _ (by simp)) (g28.1 _ (by simp)) (g28.1 _ (by simp)) g28.2 e28
  have zs : a 29 2=8 ∨ a 29 2=9 := by omega
  rcases zs with hz8 | hz9
  · have exact29 : (Q 29).take 3=[17,16,8] := by
      rw [p29sixteen,hz8]
    by_cases hc0 : c 29 3=0
    · exact False.elim
        (Terminal29SixteenEightZeroCut.caps_phase29_sixteen_eight_zero_carry_excluded
          width rows hc b hb exact29 hc0)
    · have hc1 : c 29 3=1 := by omega
      have out18 : a 30 2=18 := by
        simpa only [hz8,hc1] using data.2.2
      exact Or.inr ⟨out18,exact29,hc1⟩
  · have hc0 : c 29 3=0 := by omega
    have out9 : a 30 2=9 := by
      simpa only [hz9,hc0] using data.2.2
    have exact29 : (Q 29).take 3=[17,16,9] := by
      rw [p29sixteen,hz9]
    exact Or.inl ⟨out9,exact29,hc0⟩

/-- Original30 second13 permits only third9 or18. The third9
coefficient-wrap case is retained, not discarded. -/
theorem caps_phase30_second_thirteen_third_domain
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (hsecond : (rows.getD (b+30) []).getD 1 0=13) :
    (rows.getD (b+30) []).getD 2 0=9 ∨
    (rows.getD (b+30) []).getD 2 0=18 := by
  rcases caps_phase30_second_thirteen_history width rows hc b hb hsecond with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

#print axioms caps_phase30_second_thirteen_history
#print axioms caps_phase30_second_thirteen_third_domain
end W20ScalarT240.Terminal30ThirteenHistory
