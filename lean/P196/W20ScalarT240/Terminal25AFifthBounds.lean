import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal24SecondThree

/-!
Two original25 fifth-coordinate bounds for the A histories.
The SAME moving24 depth5 and depth6 edges supply both conclusions.
Seven private structural helpers are copied byte-exact from source11e038.
No width or inward-carry premise is added.
Source only: compilation and canonical replay pending.
-/
namespace W20ScalarT240.Terminal25AFifthBounds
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

private theorem phase24_A_fifth_domains (R T z w v c : Nat)
    (hRT : (R=14 ∧ T=11) ∨ (R=10 ∧ T=5))
    (hz : z=9 ∨ z=18) (hw : w≤18) (hv : v≤18) (hc : c≤1)
    (he : partialEdgeB 24 [14,3,z,w,v] [8,12,R,T] c=true) :
    (R=14 ∧ T=11 ∧ (v=6 ∨ v=15)) ∨
      (R=10 ∧ T=5 ∧ (v=4 ∨ v=13)) := by
  have out := moving_output 24 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 3 0) out
  change (w+z/10)%10+(z+(w+(v+c)/10)/10)%10=R at e3
  change (v+(w+z/10)/10)%10+(w+(v+c)/10)%10=T at e4
  have inner := small_decimal_carry v c hv hc
  have middle := small_decimal_carry w ((v+c)/10) hw inner
  have middlebits : (w+(v+c)/10)/10=0 ∨
      (w+(v+c)/10)/10=1 := by omega
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases hRT with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have wd : w=5 ∨ w=14 := by
      rcases hz with rfl | rfl <;>
        rcases middlebits with bit | bit <;> simp [bit] at e3 <;> omega
    refine Or.inl ⟨rfl,rfl,?_⟩
    rcases hz with rfl | rfl <;> rcases wd with rfl | rfl <;>
      rcases bits with bit | bit <;> simp [bit] at e4 <;> omega
  · have wd : w=1 ∨ w=10 := by
      rcases hz with rfl | rfl <;>
        rcases middlebits with bit | bit <;> simp [bit] at e3 <;> omega
    refine Or.inr ⟨rfl,rfl,?_⟩
    rcases hz with rfl | rfl <;> rcases wd with rfl | rfl <;>
      rcases bits with bit | bit <;> simp [bit] at e4 <;> omega

private theorem phase24_A_fifth_lower (v x c l U : Nat)
    (hv : v=6 ∨ v=15) (hx : x≤18) (hc : c≤1)
    (he : (x+l)%10+(v+(x+c)/10)%10=U) : 5≤U := by
  have inner := small_decimal_carry x c hx hc
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases hv with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase24_A_fifth_upper (v x c l U : Nat)
    (hv : v=4 ∨ v=13) (hx : x≤18) (hc : c≤1)
    (he : (x+l)%10+(v+(x+c)/10)%10=U) : U≤14 := by
  have inner := small_decimal_carry x c hx hc
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  have low : (x+l)%10≤9 := by omega
  rcases hv with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem caps_phase25_A_next_fifth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (R T : Nat)
    (h25 : (rows.getD (b+25) []).take 4=[8,12,R,T])
    (hRT : (R=14 ∧ T=11) ∨ (R=10 ∧ T=5)) :
    (R=14 ∧ T=11 ∧ 5≤(rows.getD (b+25) []).getD 4 0) ∨
      (R=10 ∧ T=5 ∧ (rows.getD (b+25) []).getD 4 0≤14) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 25).take 4=[8,12,R,T] at h25
  change (R=14 ∧ T=11 ∧ 5≤a 25 4) ∨
    (R=10 ∧ T=5 ∧ a 25 4≤14)
  have profile := Terminal24SecondThree.caps_phase23_and24_profile
    width rows hc b hb
  have second24 : a 24 1=3 := profile.2.2.1
  have zd : a 24 2=9 ∨ a 24 2=18 := by
    rcases profile.2.2.2 with h9 | h18
    · exact Or.inl h9.1
    · exact Or.inr h18
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤25) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hhead := caps_head_bulk_except45 width rows hc (b+24) (by omega) (by omega)
  have headValue : (leftRow (b+24)).getD (cut (b+24)%20) 0=14 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head24 : a 24 0=14 := hhead.trans headValue
  have p24five : (Q 24).take 5=[14,3,a 24 2,a 24 3,a 24 4] := by
    have hh := five_prefix (Q 24) (by have := hlen 24 (by decide); omega)
    change (Q 24).take 5=[a 24 0,a 24 1,a 24 2,a 24 3,a 24 4] at hh
    simpa only [head24,second24] using hh
  have p24six : (Q 24).take 6=[14,3,a 24 2,a 24 3,a 24 4,a 24 5] := by
    rw [take_succ_getD (Q 24) 5 (by have := hlen 24 (by decide); omega),p24five] <;> rfl
  have p25five : (Q 25).take 5=[8,12,R,T,a 25 4] := by
    rw [take_succ_getD (Q 25) 4 (by have := hlen 25 (by decide); omega),h25] <;> rfl
  have e24five := caps_window_partial_edge width rows hc b hb
    24 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 24 ((Q 24).take 5) ((Q 25).take 4) (c 24 5)=true at e24five
  rw [p24five,h25] at e24five
  have g24five := partial_bounds _ _ _ _ e24five
  have domain := phase24_A_fifth_domains R T _ _ _ _ hRT zd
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
  rcases domain with high | low
  · exact Or.inl ⟨high.1,high.2.1,phase24_A_fifth_lower
      (a 24 4) (a 24 5) (c 24 6)
      ((a 24 4+(a 24 3+(a 24 2)/10)/10)/10) (a 25 4)
      high.2.2 (g24six.1 _ (by simp)) g24six.2 last⟩
  · exact Or.inr ⟨low.1,low.2.1,phase24_A_fifth_upper
      (a 24 4) (a 24 5) (c 24 6)
      ((a 24 4+(a 24 3+(a 24 2)/10)/10)/10) (a 25 4)
      low.2.2 (g24six.1 _ (by simp)) g24six.2 last⟩

/-- Original25[8,12,14,11] forces its fifth coefficient to be at least5. -/
theorem caps_phase25_fourteen_eleven_fifth_ge_five
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h25 : (rows.getD (b+25) []).take 4=[8,12,14,11]) :
    5≤(rows.getD (b+25) []).getD 4 0 := by
  have result := caps_phase25_A_next_fifth width rows hc b hb 14 11 h25
    (Or.inl ⟨rfl,rfl⟩)
  rcases result with good | bad
  · exact good.2.2
  · have impossible : (14 : Nat)=10 := bad.1
    omega

/-- Original25[8,12,10,5] forces its fifth coefficient to be at most14. -/
theorem caps_phase25_ten_five_fifth_le_fourteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h25 : (rows.getD (b+25) []).take 4=[8,12,10,5]) :
    (rows.getD (b+25) []).getD 4 0≤14 := by
  have result := caps_phase25_A_next_fifth width rows hc b hb 10 5 h25
    (Or.inr ⟨rfl,rfl⟩)
  rcases result with bad | good
  · have impossible : (10 : Nat)=14 := bad.1
    omega
  · exact good.2.2

#print axioms caps_phase25_fourteen_eleven_fifth_ge_five
#print axioms caps_phase25_ten_five_fifth_le_fourteen
end W20ScalarT240.Terminal25AFifthBounds
