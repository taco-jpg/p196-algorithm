import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.MovingNineTail
import P196.W20ScalarT240.Terminal24SecondThree

/-!
Original25[8,12,10,7] has fifth at most16.
Equality forces the SAME target depth5 high carry to0 via actual24 depth6.
Source only; compilation and canonical replay pending.
-/
namespace W20ScalarT240.Terminal25TenSevenFifthGate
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

private theorem phase24_ten_seven_domain (z w v c : Nat)
    (hz : z=9 ∨ z=18) (hw : w≤18) (hv : v≤18) (hc : c≤1)
    (he : partialEdgeB 24 [14,3,z,w,v] [8,12,10,7] c=true) :
    (w=1 ∨ w=10) ∧ (v=6 ∨ v=15) := by
  have out := moving_output 24 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 3 0) out
  change (w+z/10)%10+(z+(w+(v+c)/10)/10)%10=10 at e3
  change (v+(w+z/10)/10)%10+(w+(v+c)/10)%10=7 at e4
  have inner := small_decimal_carry v c hv hc
  have middle := small_decimal_carry w ((v+c)/10) hw inner
  have middlebits : (w+(v+c)/10)/10=0 ∨
      (w+(v+c)/10)/10=1 := by omega
  have wd : w=1 ∨ w=10 := by
    rcases hz with rfl | rfl <;>
      rcases middlebits with bit | bit <;> simp [bit] at e3 <;> omega
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  refine ⟨wd,?_⟩
  rcases hz with rfl | rfl <;> rcases wd with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at e4 <;> omega

private theorem phase24_six_next_gate (x c U : Nat)
    (hx : x≤18) (hc : c≤1)
    (he : x%10+(6+(x+c)/10)%10=U) :
    U≤16 ∧ (U=16 → x=9 ∧ c=1) := by
  have bitbound := small_decimal_carry x c hx hc
  have highsmall : 6+(x+c)/10<10 := by omega
  rw [Nat.mod_eq_of_lt highsmall] at he
  have rembound : x%10≤9 := by omega
  refine ⟨by omega,?_⟩
  intro h16
  have remnine : x%10=9 := by omega
  have one : (x+c)/10=1 := by omega
  have small : x<10 := by
    by_cases small : x<10
    · exact small
    · have rem : x%10=x-10 := by omega
      rw [rem] at remnine
      omega
  rw [Nat.mod_eq_of_lt small] at remnine
  exact ⟨remnine,by omega⟩

private theorem phase24_fifteen_next_upper (x c U : Nat)
    (hx : x≤18) (hc : c≤1)
    (he : (x+1)%10+(15+(x+c)/10)%10=U) : U≤15 := by
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  have rembound : (x+1)%10≤9 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

/-- Original25[8,12,10,7] has fifth at most16; equality forces the
SAME actual25 depth5 high carry to0. -/
theorem caps_phase25_ten_seven_fifth_gate
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h25 : (rows.getD (b+25) []).take 4=[8,12,10,7]) :
    (rows.getD (b+25) []).getD 4 0≤16 ∧
      ((rows.getD (b+25) []).getD 4 0=16 →
        highCarry (b+25) (rows.getD (b+25) []) 5=0) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 25).take 4=[8,12,10,7] at h25
  change a 25 4≤16 ∧ (a 25 4=16 → c 25 5=0)
  have profile := Terminal24SecondThree.caps_phase23_and24_profile
    width rows hc b hb
  have second24 : a 24 1=3 := profile.2.2.1
  have zd : a 24 2=9 ∨ a 24 2=18 := by
    rcases profile.2.2.2 with h9 | h18
    · exact Or.inl h9.1
    · exact Or.inr h18
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤26) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead := caps_head_bulk_except45 width rows hc (b+24) (by omega) (by omega)
  have ports :
      (leftRow (b+24)).getD (cut (b+24)%20) 0=14 ∧
      leftLow (b+24) (cut (b+24))=1 ∧
      clock (b+24)=1 ∧ advance (b+24)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head24 : a 24 0=14 := hhead.trans ports.1
  have p24five : (Q 24).take 5=[14,3,a 24 2,a 24 3,a 24 4] := by
    have hh := five_prefix (Q 24) (by have := hlen 24 (by decide); omega)
    change (Q 24).take 5=[a 24 0,a 24 1,a 24 2,a 24 3,a 24 4] at hh
    simpa only [head24,second24] using hh
  have p24six : (Q 24).take 6=[14,3,a 24 2,a 24 3,a 24 4,a 24 5] := by
    rw [take_succ_getD (Q 24) 5 (by have := hlen 24 (by decide); omega),p24five] <;> rfl
  have p25five : (Q 25).take 5=[8,12,10,7,a 25 4] := by
    rw [take_succ_getD (Q 25) 4 (by have := hlen 25 (by decide); omega),h25] <;> rfl
  have e24five := caps_window_partial_edge width rows hc b hb
    24 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 24 ((Q 24).take 5) ((Q 25).take 4) (c 24 5)=true at e24five
  rw [p24five,h25] at e24five
  have g24five := partial_bounds _ _ _ _ e24five
  have domain := phase24_ten_seven_domain _ _ _ _ zd
    (g24five.1 _ (by simp)) (g24five.1 _ (by simp)) g24five.2 e24five
  have e24six := caps_window_partial_edge width rows hc b hb
    24 (by decide) 6 (by decide) hw6
  change partialEdgeB 24 ((Q 24).take 6) ((Q 25).take 5) (c 24 6)=true at e24six
  rw [p24six,p25five] at e24six
  have g24six := partial_bounds _ _ _ _ e24six
  have out := moving_output 24 _ _ _ (by decide) e24six
  have last := congrArg (fun P : List Nat => P.getD 4 0) out
  change (a 24 5+(a 24 4+(a 24 3+(a 24 2)/10)/10)/10)%10+
    (a 24 4+(a 24 5+c 24 6)/10)%10=a 25 4 at last
  have zcarry : (a 24 2)/10≤1 := by
    have hz : a 24 2≤18 := g24five.1 _ (by simp)
    omega
  have low4 : (a 24 3+(a 24 2)/10)/10≤1 :=
    small_decimal_carry _ _ (g24five.1 _ (by simp)) zcarry
  have gate : a 25 4≤16 ∧
      (a 25 4=16 → a 24 4=6 ∧ a 24 5=9 ∧ c 24 6=1) := by
    rcases domain.2 with h6 | h15
    · have lowzero : (a 24 4+(a 24 3+(a 24 2)/10)/10)/10=0 := by
        rw [h6]
        omega
      have eq6 := last
      rw [lowzero,h6] at eq6
      have smallgate := phase24_six_next_gate (a 24 5) (c 24 6) (a 25 4)
        (g24six.1 _ (by simp)) g24six.2 (by simpa only [Nat.add_zero] using eq6)
      refine ⟨smallgate.1,?_⟩
      intro h16
      exact ⟨h6,smallgate.2 h16⟩
    · have lowone : (a 24 4+(a 24 3+(a 24 2)/10)/10)/10=1 := by
        rw [h15]
        omega
      have eq15 := last
      rw [lowone,h15] at eq15
      have upper := phase24_fifteen_next_upper (a 24 5) (c 24 6) (a 25 4)
        (g24six.1 _ (by simp)) g24six.2 eq15
      exact ⟨by omega,by intro h16; omega⟩
  refine ⟨gate.1,?_⟩
  intro h16
  have equality := gate.2 h16
  have e25 := caps_window_partial_edge width rows hc b hb
    25 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 25 ((Q 25).take 5) ((Q 26).take 5) (c 25 5)=true at e25
  have target_bound := (partial_bounds _ _ _ _ e25).2
  by_cases zero : c 25 5=0
  · exact zero
  · have target_one : c 25 5=1 := by omega
    have actual24 : edgeB width (b+24) (Q 24) (Q 25)=true := by
      have he := caps_edge width rows hc (b+24) (by omega)
      have next : (b+24+1)%240=b+25 := by omega
      rw [next] at he
      exact he
    have source_nine : (Q 24).getD 5 0=9 := equality.2.1
    have source_high : highCarry (b+24) (Q 24) 6=1 := equality.2.2
    have source_low : lowCarry (b+24) (Q 24) 6=0 := by
      unfold lowCarry
      rw [p24six,ports.2.1,equality.1,equality.2.1]
      rcases zd with hz | hz <;> rcases domain.1 with hw | hw <;>
        rw [hz,hw] <;> decide +kernel
    exact False.elim (MovingNineTail.moving_nine_tail_dual_impossible
      width (b+24) (b+25) (Q 24) (Q 25) 6 actual24
      ports.2.2.1 ports.2.2.2 (by decide) hw6
      source_nine source_low source_high target_one)

#print axioms caps_phase25_ten_seven_fifth_gate
end W20ScalarT240.Terminal25TenSevenFifthGate
