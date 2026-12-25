import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

/-!
Original26/27/28 history forces the third coefficient at actual28 to be
at least9. The actual28 second coefficient is derived from the SAME moving
edge to the fixed actual29 head. ExceptionalHead supplies the accepted
original26/27 heads17/14. No independently chosen carry or repeated unknown
row is introduced; the three offsets0/80/160 remain separate.
Seven private helpers are exact credited copies from reviewed source041f3246;
two_prefix is an exact copy from source80f31374. They are source text reuse,
not imports of pending mathematical theorems. All imported modules have
prior accepted verification. Canonical compilation/replay remains pending.
-/
namespace W20ScalarT240.Terminal28ThirdLowerBound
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

private theorem two_prefix (Q : List Nat) (hQ : 2≤Q.length) :
    Q.take 2=[Q.getD 0 0,Q.getD 1 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  rw [h2,h1] <;> rfl

private theorem one_prefix (Q : List Nat) (hQ : 1≤Q.length) :
    Q.take 1=[Q.getD 0 0] := by
  have h := take_succ_getD Q 0 (by omega)
  simpa using h

private theorem phase26_thirteen_third_lower (a z c T : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 26 [17,a,z] [14,13,T] c=true) :
    4≤T := by
  have out := stationary_output 26 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change (a+1)%10+(17+(a+(z+c)/10)/10)%10=13 at e1
  change (z+(a+1)/10)%10+(a+(z+c)/10)%10=T at e2
  have hj : (z+c)/10≤1 := by omega
  have hm : (a+(z+c)/10)/10≤1 := by omega
  have mbits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
  have choices : a=5 ∨ a=14 := by
    rcases mbits with bit | bit <;> simp [bit] at e1 <;> omega
  have jbits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases choices with ha5 | ha14
  · rw [ha5] at e2
    change z%10+(5+(z+c)/10)%10=T at e2
    have lower : 4≤(5+(z+c)/10)%10 := by
      rcases jbits with bit | bit <;> simp [bit]
    omega
  · rw [ha14] at e2
    change (z+1)%10+(14+(z+c)/10)%10=T at e2
    have lower : 4≤(14+(z+c)/10)%10 := by
      rcases jbits with bit | bit <;> simp [bit]
    omega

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

private theorem zero_high_third_lower (z c q : Nat)
    (hz : z≤18) (hc : c≤1) (hlow : 4≤z)
    (hzero : (z+c)/10=0)
    (e : (z+1)%10+(z+c)%10=q) : 9≤q := by
  have hsmall : z+c<10 := by omega
  by_cases hz9 : z=9
  · have hc0 : c=0 := by omega
    simp [hz9,hc0] at e
    omega
  · have hplus : z+1<10 := by omega
    rw [Nat.mod_eq_of_lt hplus,Nat.mod_eq_of_lt hsmall] at e
    omega

/-- Every original cap has third coefficient at least9 at actual28,
independently at offsets0,80,160. The SAME26/27 history supplies the bound. -/
theorem caps_phase28_third_ge_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    9≤(rows.getD (b+28) []).getD 2 0 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change 9≤a 28 2
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hw2 : 2≤width := by omega
  have hlen (s : Nat) (hs : s≤29) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have earlier := caps_phase26_heads width rows hc (b+26) (by omega) (by omega)
  have head26 : a 26 0=17 := earlier.1
  have head27 : a 27 0=14 := earlier.2
  have fixed :
      (leftRow (b+28)).getD (cut (b+28)%20) 0=9 ∧
      (leftRow (b+29)).getD (cut (b+29)%20) 0=17 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head28 : a 28 0=9 :=
    (caps_head_bulk_except45 width rows hc (b+28) (by omega) (by omega)).trans fixed.1
  have head29 : a 29 0=17 :=
    (caps_head_bulk_except45 width rows hc (b+29) (by omega) (by omega)).trans fixed.2
  have p28two : (Q 28).take 2=[9,a 28 1] := by
    have h := two_prefix (Q 28) (by have := hlen 28 (by decide); omega)
    change (Q 28).take 2=[a 28 0,a 28 1] at h
    simpa only [head28] using h
  have p29one : (Q 29).take 1=[17] := by
    have h := one_prefix (Q 29) (by have := hlen 29 (by decide); omega)
    change (Q 29).take 1=[a 29 0] at h
    simpa only [head29] using h
  have e28 := caps_window_partial_edge width rows hc b hb
    28 (by decide) 2 (by decide) hw2
  change partialEdgeB 28 ((Q 28).take 2) ((Q 29).take 1) (c 28 2)=true at e28
  rw [p28two,p29one] at e28
  have g28 := partial_bounds 28 _ _ _ e28
  have out28 := moving_output 28 _ _ _ (by decide) e28
  have e280 := congrArg (fun P : List Nat => P.getD 0 0) out28
  change (a 28 1+1)%10+(9+(a 28 1+c 28 2)/10)%10=17 at e280
  have second28 : a 28 1=7 :=
    phase28_head_seventeen (a 28 1) (c 28 2)
      (g28.1 _ (by simp)) g28.2 e280
  have p28 : (Q 28).take 3=[9,7,a 28 2] := by
    have h := three_prefix (Q 28) (by have := hlen 28 (by decide); omega)
    change (Q 28).take 3=[a 28 0,a 28 1,a 28 2] at h
    simpa only [head28,second28] using h
  have p27 : (Q 27).take 3=[14,a 27 1,a 27 2] := by
    have h := three_prefix (Q 27) (by have := hlen 27 (by decide); omega)
    change (Q 27).take 3=[a 27 0,a 27 1,a 27 2] at h
    simpa only [head27] using h
  have e27 := caps_window_partial_edge width rows hc b hb
    27 (by decide) 3 (by decide) hw3
  change partialEdgeB 27 ((Q 27).take 3) ((Q 28).take 3) (c 27 3)=true at e27
  rw [p27,p28] at e27
  have g27 := partial_bounds 27 _ _ _ e27
  have data27 := phase27_seven_inverse (a 27 1) (a 27 2) (c 27 3) (a 28 2)
    (g27.1 _ (by simp)) (g27.1 _ (by simp)) g27.2 e27
  have p26 : (Q 26).take 3=[17,a 26 1,a 26 2] := by
    have h := three_prefix (Q 26) (by have := hlen 26 (by decide); omega)
    change (Q 26).take 3=[a 26 0,a 26 1,a 26 2] at h
    simpa only [head26] using h
  have e26 := caps_window_partial_edge width rows hc b hb
    26 (by decide) 3 (by decide) hw3
  change partialEdgeB 26 ((Q 26).take 3) ((Q 27).take 3) (c 26 3)=true at e26
  rw [p26,p27,data27.1] at e26
  have g26 := partial_bounds 26 _ _ _ e26
  have lower27 := phase26_thirteen_third_lower (a 26 1) (a 26 2) (c 26 3) (a 27 2)
    (g26.1 _ (by simp)) (g26.1 _ (by simp)) g26.2 e26
  exact zero_high_third_lower (a 27 2) (c 27 3) (a 28 2)
    (g27.1 _ (by simp)) g27.2 lower27 data27.2.1 data27.2.2

#print axioms caps_phase28_third_ge_nine
end W20ScalarT240.Terminal28ThirdLowerBound
