import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.MovingNineTail
import P196.W20ScalarT240.Terminal24SecondThree
import P196.W20ScalarT240.Terminal25SecondTwelve

/-!
The actual25 third coefficient14 forces fourth at most15.
Equality15 fixes the actual24 depth5 witness [14,3,9-or18,5,9],
with source lowCarry24(5)=0 and highCarry24(5)=1. The accepted
moving-nine dual obstruction then excludes actualH25(4)=1.
Every row and inlet is original and physical; no H26(3) is fixed.
Seven private declarations are copied exactly from2f7b08f6, and caps_edge
is copied exactly from accepted PrefixWindowCaps4e9b4a7a.
SOURCE ONLY: independent review, native compilation and official replay pending.
-/
namespace W20ScalarT240.Terminal25ThirdFourteenFourthGate
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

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

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  rw [take_succ_getD Q 4 (by omega),four_prefix Q (by omega)] <;> rfl

private theorem small_decimal_carry (x k : Nat)
    (hx : x≤18) (hk : k≤1) : (x+k)/10≤1 := by
  omega

private theorem caps_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  have hh := hc
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

private theorem phase24_five_digit_gate (v c T : Nat)
    (hv : v≤18) (hc : c≤1)
    (he : v%10+(5+(v+c)/10)%10=T) :
    T≤15 ∧ (T=15 → v=9 ∧ c=1) := by
  have kbound := small_decimal_carry v c hv hc
  have highsmall : 5+(v+c)/10<10 := by omega
  rw [Nat.mod_eq_of_lt highsmall] at he
  have digitbound : v%10<10 := Nat.mod_lt v (by decide)
  refine ⟨by omega,?_⟩
  intro hT
  have one : (v+c)/10=1 := by omega
  have remnine : v%10=9 := by omega
  have vsmall : v<10 := by
    by_cases hs : v<10
    · exact hs
    · have rem : v%10=v-10 := by omega
      rw [rem] at remnine
      omega
  rw [Nat.mod_eq_of_lt vsmall] at remnine
  exact ⟨remnine,by omega⟩

private theorem phase24_fourteen_digit_upper (v c T : Nat)
    (hv : v≤18) (hc : c≤1)
    (he : (v+1)%10+(14+(v+c)/10)%10=T) :
    T≤14 := by
  have kbound := small_decimal_carry v c hv hc
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  have digitbound : (v+1)%10<10 := Nat.mod_lt (v+1) (by decide)
  rcases bits with bit | bit
  · simp [bit] at he
    omega
  · simp [bit] at he
    omega

private theorem phase24_third_fourteen_fourth_gate (z w v c T : Nat)
    (hz : z=9 ∨ z=18) (hw : w≤18) (hv : v≤18) (hc : c≤1)
    (he : partialEdgeB 24 [14,3,z,w,v] [8,12,14,T] c=true) :
    T≤15 ∧ (T=15 → w=5 ∧ v=9 ∧ c=1) := by
  have out := moving_output 24 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change z%10+(3+(z+(w+(v+c)/10)/10)/10)%10=12 at e1
  change (w+z/10)%10+(z+(w+(v+c)/10)/10)%10=14 at e2
  change (v+(w+z/10)/10)%10+(w+(v+c)/10)%10=T at e3
  have kbound := small_decimal_carry v c hv hc
  have hbound := small_decimal_carry w ((v+c)/10) hw kbound
  have hbits : (w+(v+c)/10)/10=0 ∨ (w+(v+c)/10)/10=1 := by omega
  rcases hz with rfl | rfl
  · have hzero : (w+(v+c)/10)/10=0 := by
      rcases hbits with bit | bit
      · exact bit
      · simp [bit] at e1
    have wsmall : w<10 := by omega
    simp [hzero,Nat.mod_eq_of_lt wsmall] at e2
    have wf : w=5 := by omega
    rw [wf] at e3
    change v%10+(5+(v+c)/10)%10=T at e3
    have gate := phase24_five_digit_gate v c T hv hc e3
    exact ⟨gate.1,fun hT => ⟨wf,(gate.2 hT).1,(gate.2 hT).2⟩⟩
  · rcases hbits with hzero | hone
    · have wsmall : w<10 := by omega
      simp [hzero] at e2
      have wnine : w≠9 := by
        intro h9
        simp [h9] at e2
      have plus_small : w+1<10 := by omega
      rw [Nat.mod_eq_of_lt plus_small] at e2
      have wf : w=5 := by omega
      rw [wf] at e3
      change v%10+(5+(v+c)/10)%10=T at e3
      have gate := phase24_five_digit_gate v c T hv hc e3
      exact ⟨gate.1,fun hT => ⟨wf,(gate.2 hT).1,(gate.2 hT).2⟩⟩
    · simp [hone] at e2
      have wnine : w≠9 := by
        intro h9
        simp [h9] at e2
      have wlarge : 10≤w := by omega
      have rem : (w+1)%10=w-9 := by omega
      rw [rem] at e2
      have wf : w=14 := by omega
      rw [wf] at e3
      change (v+1)%10+(14+(v+c)/10)%10=T at e3
      have upper := phase24_fourteen_digit_upper v c T hv hc e3
      refine ⟨by omega,?_⟩
      intro hT
      have impossible : False := by omega
      exact impossible.elim

/-- Original25 third14 has fourth at most15; equality has actual high inlet0.
The equality obstruction uses the SAME full original24 moving edge. -/
theorem caps_phase25_third_fourteen_fourth_gate
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (hthird : (rows.getD (b+25) []).getD 2 0=14) :
    (rows.getD (b+25) []).getD 3 0≤15 ∧
      ((rows.getD (b+25) []).getD 3 0=15 →
        highCarry (b+25) (rows.getD (b+25) []) 4=0) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 25 2=14 at hthird
  change a 25 3≤15 ∧ (a 25 3=15 → c 25 4=0)
  have profile24 := Terminal24SecondThree.caps_phase23_and24_profile
    width rows hc b hb
  have second24 : a 24 1=3 := profile24.2.2.1
  have third24 : a 24 2=9 ∨ a 24 2=18 := by
    rcases profile24.2.2.2 with h9 | h18
    · exact Or.inl h9.1
    · exact Or.inr h18
  have second25 := (Terminal25SecondTwelve.caps_phase25_to28_seconds
    width rows hc b hb).1
  change a 25 1=12 at second25
  have hw6 := caps_width_six width rows hc
  have hw5 : 5≤width := by omega
  have hw4 : 4≤width := by omega
  have hlen (s : Nat) (hs : s≤26) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead (s : Nat) (hs0 : 24≤s) (hs1 : s≤25) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s) (by omega) (by omega)
  have ports :
      (leftRow (b+24)).getD (cut (b+24)%20) 0=14 ∧
      (leftRow (b+25)).getD (cut (b+25)%20) 0=8 ∧
      leftLow (b+24) (cut (b+24))=1 ∧
      clock (b+24)=1 ∧ advance (b+24)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head24 := (hhead 24 (by decide) (by decide)).trans ports.1
  have head25 := (hhead 25 (by decide) (by decide)).trans ports.2.1
  have p24 : (Q 24).take 5=[14,3,a 24 2,a 24 3,a 24 4] := by
    have hh := five_prefix (Q 24) (by have := hlen 24 (by decide); omega)
    change (Q 24).take 5=[a 24 0,a 24 1,a 24 2,a 24 3,a 24 4] at hh
    simpa only [head24,second24] using hh
  have p25 : (Q 25).take 4=[8,12,14,a 25 3] := by
    have hh := four_prefix (Q 25) (by have := hlen 25 (by decide); omega)
    change (Q 25).take 4=[a 25 0,a 25 1,a 25 2,a 25 3] at hh
    simpa only [head25,second25,hthird] using hh
  have e24 := caps_window_partial_edge width rows hc b hb
    24 (by decide) 5 (by decide) hw5
  change partialEdgeB 24 ((Q 24).take 5) ((Q 25).take 4) (c 24 5)=true at e24
  rw [p24,p25] at e24
  have bounds24 := partial_bounds 24 _ _ _ e24
  have gate := phase24_third_fourteen_fourth_gate
    (a 24 2) (a 24 3) (a 24 4) (c 24 5) (a 25 3)
    third24 (bounds24.1 _ (by simp)) (bounds24.1 _ (by simp)) bounds24.2 e24
  refine ⟨gate.1,?_⟩
  intro hT
  have equality := gate.2 hT
  have e25 := caps_window_partial_edge width rows hc b hb
    25 (by decide) 4 (by decide) hw4
  change partialEdgeB 25 ((Q 25).take 4) ((Q 26).take 4) (c 25 4)=true at e25
  have target_bound := (partial_bounds 25 _ _ _ e25).2
  by_cases hzero : c 25 4=0
  · exact hzero
  · have target_one : c 25 4=1 := by omega
    have actual24 : edgeB width (b+24) (Q 24) (Q 25)=true := by
      have he := caps_edge width rows hc (b+24) (by omega)
      have next : (b+24+1)%240=b+25 := by omega
      rw [next] at he
      exact he
    have source_nine : (Q 24).getD 4 0=9 := equality.2.1
    have source_high : highCarry (b+24) (Q 24) 5=1 := equality.2.2
    have source_low : lowCarry (b+24) (Q 24) 5=0 := by
      unfold lowCarry
      rw [p24,equality.1,equality.2.1,ports.2.2.1]
      rcases third24 with h9 | h18
      · rw [h9] <;> rfl
      · rw [h18] <;> rfl
    exact False.elim (MovingNineTail.moving_nine_tail_dual_impossible
      width (b+24) (b+25) (Q 24) (Q 25) 5 actual24
      ports.2.2.2.1 ports.2.2.2.2 (by decide) hw5
      source_nine source_low source_high target_one)

#print axioms caps_phase25_third_fourteen_fourth_gate
end W20ScalarT240.Terminal25ThirdFourteenFourthGate
