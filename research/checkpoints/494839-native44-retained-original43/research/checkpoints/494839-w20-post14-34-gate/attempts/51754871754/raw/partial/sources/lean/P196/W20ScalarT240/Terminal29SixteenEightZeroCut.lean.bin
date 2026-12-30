import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.MovingNineTail

/-!
The original29 prefix [17,16,8] cannot have actual high carry zero at
depth3. The SAME original moving28 edge forces its actual source prefix
[9,7,18,9], low carry1 and high carry0 at depth4. The accepted regular
moving-nine-tail obstruction applies to the complete physical edge.
A second endpoint derives those exact original29 premises from an
original30 prefix [15,13,17]; it assumes no independently chosen inlet.

Nine private helper declarations are copied byte-for-byte from reviewed
Terminal31EightTenElevenThirteenCut blob041f3246cf3dca058fab48c9ac6458c0352df73e:
stationary_output, moving_output, partial_bounds, take_succ_getD,
three_prefix, four_prefix, digit_high_one, digit_high_zero, and
phase28_head_seventeen. The local caps_edge_at projection is copied
byte-for-byte from Terminal40ZeroThird
blob86137f3f9d147a168f7e894100de0c9d8ef6312a.
Only accepted mathematical modules are imported. No source theorem from
either credited copy origin is assumed. Every unknown row and actual
inward carry remains separate at offsets0,80,160.
SOURCE ONLY: canonical compilation, replay, and endpoint audit pending.
-/
namespace W20ScalarT240.Terminal29SixteenEightZeroCut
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

private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  have hh := hc
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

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

private theorem phase29_thirteen_seventeen_source (a z c : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (he : partialEdgeB 29 [17,a,z] [15,13,17] c=true) :
    a=16 ∧ z=8 ∧ c=0 := by
  have out := stationary_output 29 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 7+(17+(a+(z+c)/10)/10)%10=15 at e0
  change (a+1)%10+(a+(z+c)/10)%10=13 at e1
  change (z+(a+1)/10)%10+(z+c)%10=17 at e2
  have hj : (z+c)/10≤1 := by omega
  have hm : (a+(z+c)/10)/10≤1 := by omega
  have outer : (a+(z+c)/10)/10=1 := by
    have bits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have first := digit_high_one a ((z+c)/10) 13
    ha hj outer (by decide) e1
  have pair : a=16 ∧ (z+c)/10=0 := by omega
  rw [pair.1] at e2
  change (z+1)%10+(z+c)%10=17 at e2
  have second := digit_high_zero z c 17 hz hc pair.2 (by decide) e2
  exact ⟨pair.1,by omega,by omega⟩

/-- The actual original29 prefix [17,16,8] and its actual depth3
high carry0 contradict the SAME complete original28 moving edge. -/
theorem caps_phase29_sixteen_eight_zero_carry_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h29 : (rows.getD (b+29) []).take 3=[17,16,8])
    (hzero : highCarry (b+29) (rows.getD (b+29) []) 3=0) :
    False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (i : Nat) := (Q 28).getD i 0
  let c := highCarry (b+28) (Q 28) 4
  change (Q 29).take 3=[17,16,8] at h29
  change highCarry (b+29) (Q 29) 3=0 at hzero
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hlen28 : (Q 28).length=width :=
    (caps_head_data width rows hc (b+28) (by omega)).source_length
  have hhead := caps_head_eq_bulk_outside_exceptions width rows hc (b+28)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have ports :
      (leftRow (b+28)).getD (cut (b+28)%20) 0=9 ∧
      clock (b+28)=1 ∧ advance (b+28)=1 ∧
      leftLow (b+28) (cut (b+28))=1 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  change a 0=(leftRow (b+28)).getD (cut (b+28)%20) 0 at hhead
  have head28 : a 0=9 := hhead.trans ports.1
  have p28 : (Q 28).take 4=[9,a 1,a 2,a 3] := by
    have h := four_prefix (Q 28) (by omega)
    change (Q 28).take 4=[a 0,a 1,a 2,a 3] at h
    simpa only [head28] using h
  have e28 := caps_window_partial_edge width rows hc b hb
    28 (by decide) 4 (by decide) hw4
  change partialEdgeB 28 ((Q 28).take 4) ((Q 29).take 3) c=true at e28
  rw [p28,h29] at e28
  have g28 := partial_bounds 28 _ _ _ e28
  have data := phase28_sixteen_eight_source (a 1) (a 2) (a 3) c
    (g28.1 _ (by simp)) (g28.1 _ (by simp)) (g28.1 _ (by simp)) g28.2 e28
  have exact28 : (Q 28).take 4=[9,7,18,9] := by
    rw [p28,data.1,data.2.1,data.2.2.1]
  have low : lowCarry (b+28) (Q 28) 4=1 := by
    unfold lowCarry
    rw [exact28,ports.2.2.2] <;> rfl
  have full := caps_edge_at width rows hc (b+28) (by omega)
  have hindex : (b+28+1)%240=b+29 := by omega
  rw [hindex] at full
  change edgeB width (b+28) (Q 28) (Q 29)=true at full
  exact MovingNineTail.moving_nine_tail_impossible
    width (b+28) (b+29) (Q 28) (Q 29) 4
    full ports.2.1 ports.2.2.1 (by decide) hw4
    data.2.2.1 low data.2.2.2 hzero

/-- The actual original30 prefix [15,13,17] is impossible.
Its SAME original29 predecessor must have prefix [17,16,8]
and actual depth3 high carry0, so the preceding endpoint applies. -/
theorem caps_phase30_prefix_ne_fifteen_thirteen_seventeen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+30) []).take 3≠[15,13,17] := by
  intro h30
  let Q (s : Nat) := rows.getD (b+s) []
  let a (i : Nat) := (Q 29).getD i 0
  let c := highCarry (b+29) (Q 29) 3
  change (Q 30).take 3=[15,13,17] at h30
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hlen29 : (Q 29).length=width :=
    (caps_head_data width rows hc (b+29) (by omega)).source_length
  have hhead := caps_head_eq_bulk_outside_exceptions width rows hc (b+29)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have head_value : (leftRow (b+29)).getD (cut (b+29)%20) 0=17 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  change a 0=(leftRow (b+29)).getD (cut (b+29)%20) 0 at hhead
  have head29 : a 0=17 := hhead.trans head_value
  have p29 : (Q 29).take 3=[17,a 1,a 2] := by
    have h := three_prefix (Q 29) (by omega)
    change (Q 29).take 3=[a 0,a 1,a 2] at h
    simpa only [head29] using h
  have e29 := caps_window_partial_edge width rows hc b hb
    29 (by decide) 3 (by decide) hw3
  change partialEdgeB 29 ((Q 29).take 3) ((Q 30).take 3) c=true at e29
  rw [p29,h30] at e29
  have g29 := partial_bounds 29 _ _ _ e29
  have data := phase29_thirteen_seventeen_source (a 1) (a 2) c
    (g29.1 _ (by simp)) (g29.1 _ (by simp)) g29.2 e29
  have exact29 : (Q 29).take 3=[17,16,8] := by
    rw [p29,data.1,data.2.1]
  exact caps_phase29_sixteen_eight_zero_carry_excluded
    width rows hc b hb exact29 data.2.2

#print axioms caps_phase29_sixteen_eight_zero_carry_excluded
#print axioms caps_phase30_prefix_ne_fifteen_thirteen_seventeen
end W20ScalarT240.Terminal29SixteenEightZeroCut
