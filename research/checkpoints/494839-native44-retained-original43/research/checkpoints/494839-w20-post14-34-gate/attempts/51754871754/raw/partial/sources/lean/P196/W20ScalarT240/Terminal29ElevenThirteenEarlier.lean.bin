import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal28ThirdLowerBound
import P196.W20ScalarT240.Terminal31EightTenTwelveHistory

/-!
Original29[17,11,13] fixes SAME28[9,7,13,18] and SAME27[14,13,6,9]
with actualH27(4)=0. The source third4 alternative of the moving28
inverse is removed only by the reviewed unconditional actual28
third>=9 theorem. No source28 depth4 carry is fixed or selected.
The second endpoint composes the existing actual31[8,10,12] history.

Ten private declarations are exact copies from reviewed041f3246:
stationary_output, moving_output, partial_bounds, take_succ_getD,
three_prefix, four_prefix, digit_high_one, digit_high_zero,
phase28_head_seventeen, phase28_eleven_third_data.
phase27_seven_inverse is an exact copy from reviewed8e01b1bb.
Complete original29/27 rows, actual depths, and independent b0/80/160
are preserved. The two research imports are source-reviewed,
uncompiled and unreplayed; the other four imports are accepted.
SOURCE ONLY: compilation, official replay, and endpoint audit pending.
-/
namespace W20ScalarT240.Terminal29ElevenThirteenEarlier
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

private theorem phase28_eleven_third_data (q r k B : Nat)
    (hq : q≤18) (hr : r≤18) (hk : k≤1)
    (e1 : q%10+(7+(q+(r+k)/10)/10)%10=11)
    (e2 : (r+q/10)%10+(q+(r+k)/10)%10=B) :
    B≤14 ∧ (B=13 → (q=4 ∧ r=9 ∧ k=0) ∨ r=18) := by
  have hj : (r+k)/10≤1 := by omega
  have hm : (q+(r+k)/10)/10≤1 := by omega
  have outer_small : 7+(q+(r+k)/10)/10<10 := by omega
  rw [Nat.mod_eq_of_lt outer_small] at e1
  have outer_bits : (q+(r+k)/10)/10=0 ∨
      (q+(r+k)/10)/10=1 := by omega
  have qs : q=4 ∨ q=13 := by
    rcases outer_bits with bit | bit <;> rw [bit] at e1 <;> omega
  have inner_bits : (r+k)/10=0 ∨ (r+k)/10=1 := by omega
  rcases qs with hq4 | hq13
  · rw [hq4] at e2
    rcases inner_bits with bit | bit
    · simp [bit] at e2
      refine ⟨by omega,?_⟩
      intro hB
      have rsmall : r+k<10 := by omega
      have rr : r=9 := by omega
      exact Or.inl ⟨hq4,rr,by omega⟩
    · simp [bit] at e2
      refine ⟨by omega,?_⟩
      intro hB
      have rlarge : 10≤r+k := by omega
      exact Or.inr (by omega)
  · rw [hq13] at e2
    rcases inner_bits with bit | bit
    · simp [bit] at e2
      refine ⟨by omega,?_⟩
      intro hB
      omega
    · simp [bit] at e2
      refine ⟨by omega,?_⟩
      intro hB
      have rlarge : 10≤r+k := by omega
      exact Or.inr (by omega)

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

private theorem phase28_eleven_thirteen_source (p q r c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (hqlower : 9≤q)
    (he : partialEdgeB 28 [9,p,q,r] [17,11,13] c=true) :
    p=7 ∧ q=13 ∧ r=18 := by
  have out := moving_output 28 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change (p+1)%10+(9+(p+(q+(r+c)/10)/10)/10)%10=17 at e0
  have hj : (r+c)/10≤1 := by omega
  have hm : (q+(r+c)/10)/10≤1 := by omega
  have hp7 := phase28_head_seventeen p ((q+(r+c)/10)/10) hp hm e0
  rw [hp7] at e1 e2
  change q%10+(7+(q+(r+c)/10)/10)%10=11 at e1
  change (r+q/10)%10+(q+(r+c)/10)%10=13 at e2
  have tail := phase28_eleven_third_data q r c 13 hq hr hc e1 e2
  have hr18 : r=18 := by
    rcases tail.2 rfl with ⟨hq4,hr9,hc0⟩ | hh
    · omega
    · exact hh
  have near : (r+c)/10=1 := by omega
  have outer : (q+(r+c)/10)/10=1 := by
    rw [near]
    omega
  rw [outer] at e1
  change q%10+8=11 at e1
  have hq13 : q=13 := by omega
  exact ⟨hp7,hq13,hr18⟩

private theorem phase27_thirteen_eighteen_fourth (w c : Nat)
    (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 27 [14,13,6,w] [9,7,13,18] c=true) :
    w=9 ∧ c=0 := by
  have out := stationary_output 27 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 7+(6+(w+c)/10)%10=13 at e2
  change w%10+(w+c)%10=18 at e3
  have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  have zero : (w+c)/10=0 := by
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e2
  have small : w+c<10 := by omega
  have wsmall : w<10 := by omega
  rw [Nat.mod_eq_of_lt wsmall,Nat.mod_eq_of_lt small] at e3
  exact ⟨by omega,by omega⟩

/-- Original29[17,11,13] fixes the SAME28/27 four-prefixes
and the actual27 depth4 high carry, without a target carry premise. -/
theorem caps_phase29_eleven_thirteen_earlier_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h29 : (rows.getD (b+29) []).take 3=[17,11,13]) :
    (rows.getD (b+28) []).take 4=[9,7,13,18] ∧
    (rows.getD (b+27) []).take 4=[14,13,6,9] ∧
    highCarry (b+27) (rows.getD (b+27) []) 4=0 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 29).take 3=[17,11,13] at h29
  change (Q 28).take 4=[9,7,13,18] ∧ (Q 27).take 4=[14,13,6,9] ∧ c 27 4=0
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hw4 : 4≤width := by omega
  have hlen (s : Nat) (hs : s≤28) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have earlier := caps_phase26_heads width rows hc (b+26) (by omega) (by omega)
  have head27 : a 27 0=14 := earlier.2
  have head_value : (leftRow (b+28)).getD (cut (b+28)%20) 0=9 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head28 : a 28 0=9 :=
    (caps_head_bulk_except45 width rows hc (b+28) (by omega) (by omega)).trans head_value
  have p28 : (Q 28).take 4=[9,a 28 1,a 28 2,a 28 3] := by
    have h := four_prefix (Q 28) (by have := hlen 28 (by decide); omega)
    change (Q 28).take 4=[a 28 0,a 28 1,a 28 2,a 28 3] at h
    simpa only [head28] using h
  have e28 := caps_window_partial_edge width rows hc b hb
    28 (by decide) 4 (by decide) hw4
  change partialEdgeB 28 ((Q 28).take 4) ((Q 29).take 3) (c 28 4)=true at e28
  rw [p28,h29] at e28
  have g28 := partial_bounds 28 _ _ _ e28
  have lower28 := Terminal28ThirdLowerBound.caps_phase28_third_ge_nine width rows hc b hb
  change 9≤a 28 2 at lower28
  have data28 := phase28_eleven_thirteen_source (a 28 1) (a 28 2) (a 28 3) (c 28 4)
    (g28.1 _ (by simp)) (g28.1 _ (by simp)) (g28.1 _ (by simp))
    g28.2 lower28 e28
  have exact28 : (Q 28).take 4=[9,7,13,18] := by
    rw [p28,data28.1,data28.2.1,data28.2.2]
  have p28three : (Q 28).take 3=[9,7,13] := by
    have h := congrArg (fun P : List Nat => P.take 3) exact28
    simpa only [List.take_take] using h
  have p27three : (Q 27).take 3=[14,a 27 1,a 27 2] := by
    have h := three_prefix (Q 27) (by have := hlen 27 (by decide); omega)
    change (Q 27).take 3=[a 27 0,a 27 1,a 27 2] at h
    simpa only [head27] using h
  have e27three := caps_window_partial_edge width rows hc b hb
    27 (by decide) 3 (by decide) hw3
  change partialEdgeB 27 ((Q 27).take 3) ((Q 28).take 3) (c 27 3)=true at e27three
  rw [p27three,p28three] at e27three
  have g27three := partial_bounds 27 _ _ _ e27three
  have data27 := phase27_seven_inverse (a 27 1) (a 27 2) (c 27 3) 13
    (g27three.1 _ (by simp)) (g27three.1 _ (by simp)) g27three.2 e27three
  have digits27 := digit_high_zero (a 27 2) (c 27 3) 13
    (g27three.1 _ (by simp)) g27three.2 data27.2.1 (by decide) data27.2.2
  have third27 : a 27 2=6 := by omega
  have p27four : (Q 27).take 4=[14,13,6,a 27 3] := by
    have h := four_prefix (Q 27) (by have := hlen 27 (by decide); omega)
    change (Q 27).take 4=[a 27 0,a 27 1,a 27 2,a 27 3] at h
    simpa only [head27,data27.1,third27] using h
  have e27four := caps_window_partial_edge width rows hc b hb
    27 (by decide) 4 (by decide) hw4
  change partialEdgeB 27 ((Q 27).take 4) ((Q 28).take 4) (c 27 4)=true at e27four
  rw [p27four,exact28] at e27four
  have g27four := partial_bounds 27 _ _ _ e27four
  have last27 := phase27_thirteen_eighteen_fourth (a 27 3) (c 27 4)
    (g27four.1 _ (by simp)) g27four.2 e27four
  have exact27 : (Q 27).take 4=[14,13,6,9] := by
    rw [p27four,last27.1]
  exact ⟨exact28,exact27,last27.2⟩

/-- The reviewed original31[8,10,12] profile supplies the actual29
premise of the preceding SAME-history theorem. -/
theorem caps_phase31_eight_ten_twelve_earlier_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 3=[8,10,12]) :
    (rows.getD (b+28) []).take 4=[9,7,13,18] ∧
    (rows.getD (b+27) []).take 4=[14,13,6,9] ∧
    highCarry (b+27) (rows.getD (b+27) []) 4=0 := by
  have history := Terminal31EightTenTwelveHistory.caps_phase31_eight_ten_twelve_history
    width rows hc b hb h31
  exact caps_phase29_eleven_thirteen_earlier_history width rows hc b hb history.2.1

#print axioms caps_phase29_eleven_thirteen_earlier_history
#print axioms caps_phase31_eight_ten_twelve_earlier_history
end W20ScalarT240.Terminal29ElevenThirteenEarlier
