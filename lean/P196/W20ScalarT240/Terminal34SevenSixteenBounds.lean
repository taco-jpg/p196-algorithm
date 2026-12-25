import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

/-! Complementary original34 fourth bounds from the SAME32/33 history.
Five list/stationary-edge helpers are exact credited copies from8c206;
moving_output and five_prefix are copied from8cea.
Only accepted theorem modules are imported. The actual prefix premises
and all original-row suffix carries remain explicit.
SOURCE ONLY: compilation, official replay and endpoint audit pending. -/
namespace W20ScalarT240.Terminal34SevenSixteenBounds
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

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  rw [take_succ_getD Q 4 (by omega),four_prefix Q (by omega)] <;> rfl

private theorem phase33_two_headers (a z c A Z : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1)
    (hmode : (A=7 ∧ Z=13) ∨ (A=16 ∧ Z=4))
    (he : partialEdgeB 33 [10,a,z] [1,A,Z] c=true) :
    (A=7 ∧ Z=13 ∧ a=3 ∧ z=6 ∧ c=1) ∨
    (A=16 ∧ Z=4 ∧ a=7 ∧ z=12 ∧ c=0) := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 1+(10+(a+(z+c)/10)/10)%10=1 at e0
  change (a+1)%10+(a+(z+c)/10)%10=A at e1
  change (z+(a+1)/10)%10+(z+c)%10=Z at e2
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
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hmode with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have pair : a=3 ∧ (z+c)/10=0 := by
      rcases bits with bit | bit
      · rw [bit] at e1
        exact ⟨by omega,bit⟩
      · rw [bit] at e1
        omega
    rw [pair.1] at e2
    change z%10+(z+c)%10=13 at e2
    have zsmall : z+c<10 := by omega
    rw [Nat.mod_eq_of_lt (show z<10 by omega),Nat.mod_eq_of_lt zsmall] at e2
    exact Or.inl ⟨rfl,rfl,pair.1,by omega,by omega⟩
  · have pair : a=7 ∧ (z+c)/10=1 := by
      rcases bits with bit | bit
      · rw [bit] at e1
        omega
      · rw [bit] at e1
        exact ⟨by omega,bit⟩
    rw [pair.1] at e2
    change z%10+(z+c)%10=4 at e2
    have zlarge : 10≤z := by
      by_cases h : 10≤z
      · exact h
      · have hz9 : z=9 := by omega
        have hc1 : c=1 := by omega
        rw [hz9,hc1] at e2
        omega
    have zm : z%10=z-10 := by omega
    have zcm : (z+c)%10=z+c-10 := by omega
    rw [zm,zcm] at e2
    exact Or.inr ⟨rfl,rfl,pair.1,by omega,by omega⟩

private theorem scalar_carry_bound (v c : Nat)
    (hv : v≤18) (hc : c≤1) : (v+c)/10≤1 := by
  omega

private theorem phase32_head_scalar (p j : Nat)
    (hp : p≤18) (hj : j≤1)
    (he : (p+1)%10+(18+(p+j)/10)%10=10) :
    p=1 ∨ p=10 := by
  have bits : (p+j)/10=0 ∨ (p+j)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase32_third_from_three (p q k : Nat)
    (hp : p=1 ∨ p=10) (hq : q≤18) (hk : k≤1)
    (he : (q+(p+1)/10)%10+(p+(q+k)/10)%10=3) :
    q=2 ∨ q=11 := by
  have bits : (q+k)/10=0 ∨ (q+k)/10=1 := by omega
  rcases hp with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase32_third_from_seven (p q k : Nat)
    (hp : p=1 ∨ p=10) (hq : q≤18) (hk : k≤1)
    (he : (q+(p+1)/10)%10+(p+(q+k)/10)%10=7) :
    q=6 ∨ q=15 := by
  have bits : (q+k)/10=0 ∨ (q+k)/10=1 := by omega
  rcases hp with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase32_stable_low_carry (q l : Nat)
    (hq : q=2 ∨ q=11 ∨ q=6 ∨ q=15) (hl : l≤1) :
    (q+l)/10=q/10 := by
  rcases hq with rfl | rfl | rfl | rfl <;> omega

private theorem phase32_fourth_from_six (q r k : Nat)
    (hq : q=2 ∨ q=11) (hr : r≤18) (hk : k≤1)
    (he : (r+q/10)%10+(q+(r+k)/10)%10=6) :
    r=4 ∨ r=13 := by
  have bits : (r+k)/10=0 ∨ (r+k)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase32_fourth_from_twelve (q r k : Nat)
    (hq : q=6 ∨ q=15) (hr : r≤18) (hk : k≤1)
    (he : (r+q/10)%10+(q+(r+k)/10)%10=12) :
    r=6 ∨ r=15 := by
  have bits : (r+k)/10=0 ∨ (r+k)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase32_first_high_upper (r k : Nat)
    (hr : r=4 ∨ r=13) (hk : k≤1) :
    (r+k)%10≤5 := by
  have bits : k=0 ∨ k=1 := by omega
  rcases hr with rfl | rfl <;> rcases bits with rfl | rfl <;> decide

private theorem phase32_second_high_lower (r k : Nat)
    (hr : r=6 ∨ r=15) (hk : k≤1) :
    5≤(r+k)%10 := by
  have bits : k=0 ∨ k=1 := by omega
  rcases hr with rfl | rfl <;> rcases bits with rfl | rfl <;> decide

private theorem scalar_output_upper (low high T : Nat)
    (hlow : low<10) (hhigh : high≤5) (he : low+high=T) :
    T≤14 := by
  omega

private theorem scalar_output_lower (low high T : Nat)
    (hhigh : 5≤high) (he : low+high=T) :
    5≤T := by
  omega

private theorem phase32_head_ten (p q r s c U V T : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hs : s≤18) (hc : c≤1)
    (he : partialEdgeB 32 [18,p,q,r,s] [10,U,V,T] c=true) :
    p=1 ∨ p=10 := by
  have e := congrArg (fun P : List Nat => P.getD 0 0)
    (moving_output 32 _ _ _ (by decide) he)
  change (p+1)%10+(18+(p+(q+(r+(s+c)/10)/10)/10)/10)%10=10 at e
  have h1 := scalar_carry_bound s c hs hc
  have h2 := scalar_carry_bound r ((s+c)/10) hr h1
  have h3 := scalar_carry_bound q ((r+(s+c)/10)/10) hq h2
  exact phase32_head_scalar p ((q+(r+(s+c)/10)/10)/10) hp h3 e

private theorem phase32_three_six_fourth_upper (p q r s c T : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hs : s≤18) (hc : c≤1)
    (he : partialEdgeB 32 [18,p,q,r,s] [10,3,6,T] c=true) :
    T≤14 := by
  have ps := phase32_head_ten p q r s c 3 6 T hp hq hr hs hc he
  have out := moving_output 32 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change (q+(p+1)/10)%10+(p+(q+(r+(s+c)/10)/10)/10)%10=3 at e1
  change (r+(q+(p+1)/10)/10)%10+(q+(r+(s+c)/10)/10)%10=6 at e2
  change (s+(r+(q+(p+1)/10)/10)/10)%10+(r+(s+c)/10)%10=T at e3
  have hk := scalar_carry_bound s c hs hc
  have hj := scalar_carry_bound r ((s+c)/10) hr hk
  have qs := phase32_third_from_three p q ((r+(s+c)/10)/10) ps hq hj e1
  have hpbit := scalar_carry_bound p 1 hp (by decide)
  have qdomain : q=2 ∨ q=11 ∨ q=6 ∨ q=15 := by
    rcases qs with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have low := phase32_stable_low_carry q ((p+1)/10) qdomain hpbit
  rw [low] at e2
  have rs := phase32_fourth_from_six q r ((s+c)/10) qs hr hk e2
  have high := phase32_first_high_upper r ((s+c)/10) rs hk
  exact scalar_output_upper _ _ T (Nat.mod_lt _ (by decide)) high e3

private theorem phase32_seven_twelve_fourth_lower (p q r s c T : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hs : s≤18) (hc : c≤1)
    (he : partialEdgeB 32 [18,p,q,r,s] [10,7,12,T] c=true) :
    5≤T := by
  have ps := phase32_head_ten p q r s c 7 12 T hp hq hr hs hc he
  have out := moving_output 32 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change (q+(p+1)/10)%10+(p+(q+(r+(s+c)/10)/10)/10)%10=7 at e1
  change (r+(q+(p+1)/10)/10)%10+(q+(r+(s+c)/10)/10)%10=12 at e2
  change (s+(r+(q+(p+1)/10)/10)/10)%10+(r+(s+c)/10)%10=T at e3
  have hk := scalar_carry_bound s c hs hc
  have hj := scalar_carry_bound r ((s+c)/10) hr hk
  have qs := phase32_third_from_seven p q ((r+(s+c)/10)/10) ps hq hj e1
  have hpbit := scalar_carry_bound p 1 hp (by decide)
  have qdomain : q=2 ∨ q=11 ∨ q=6 ∨ q=15 := by
    rcases qs with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have low := phase32_stable_low_carry q ((p+1)/10) qdomain hpbit
  rw [low] at e2
  have rs := phase32_fourth_from_twelve q r ((s+c)/10) qs hr hk e2
  have high := phase32_second_high_lower r ((s+c)/10) rs hk
  exact scalar_output_lower _ _ T high e3

private theorem phase33_three_six_fourth_upper (v c T : Nat)
    (hv : v≤14) (hc : c≤1)
    (he : partialEdgeB 33 [10,3,6,v] [1,7,13,T] c=true) :
    T≤9 := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 6+(6+(v+c)/10)%10=13 at e2
  change v%10+(v+c)%10=T at e3
  have bound : (v+c)/10≤1 := by omega
  have carry : (v+c)/10=1 := by
    have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e2
    · exact bit
  by_cases hv9 : v=9
  · have hc1 : c=1 := by omega
    rw [hv9,hc1] at e3
    omega
  · have large : 10≤v := by omega
    have vm : v%10=v-10 := by omega
    have vcm : (v+c)%10=v+c-10 := by omega
    rw [vm,vcm] at e3
    omega

private theorem phase33_seven_twelve_fourth_domain (v c T : Nat)
    (hv : v≤18) (hc : c≤1) (hlower : 5≤v)
    (he : partialEdgeB 33 [10,7,12,v] [1,16,4,T] c=true) :
    T=9 ∨ 11≤T := by
  have out := stationary_output 33 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 2+(12+(v+c)/10)%10=4 at e2
  change (v+1)%10+(v+c)%10=T at e3
  have bound : (v+c)/10≤1 := by omega
  have carry : (v+c)/10=0 := by
    have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e2
  have small : v+c<10 := by omega
  by_cases hv9 : v=9
  · have hc0 : c=0 := by omega
    rw [hv9,hc0] at e3
    exact Or.inl (by omega)
  · have vplus : v+1<10 := by omega
    rw [Nat.mod_eq_of_lt vplus,Nat.mod_eq_of_lt small] at e3
    exact Or.inr (by omega)

private theorem caps_phase34_mode_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (A Z : Nat)
    (hmode : (A=7 ∧ Z=13) ∨ (A=16 ∧ Z=4))
    (h34 : (rows.getD (b+34) []).take 3=[1,A,Z]) :
    (A=7 ∧ Z=13 ∧ (rows.getD (b+34) []).getD 3 0≤9) ∨
    (A=16 ∧ Z=4 ∧ ((rows.getD (b+34) []).getD 3 0=9 ∨
      11≤(rows.getD (b+34) []).getD 3 0)) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  have hw6 := caps_width_six width rows hc
  have hw5 : 5≤width := by omega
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
      (leftRow (b+33)).getD (cut (b+33)%20) 0=10 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head32 := (hhead 32 (by decide) (by decide)).trans ports.1
  have head33 := (hhead 33 (by decide) (by decide)).trans ports.2
  change (Q 34).take 3=[1,A,Z] at h34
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
  have alternatives := phase33_two_headers (a 33 1) (a 33 2) (c 33 3) A Z
    (g33three.1 _ (by simp)) (g33three.1 _ (by simp))
    g33three.2 hmode e33three
  have p33four : (Q 33).take 4=[10,a 33 1,a 33 2,a 33 3] := by
    rw [take_succ_getD (Q 33) 3 (by have := hlen 33 (by decide); omega),
      p33three] <;> rfl
  have p34four : (Q 34).take 4=[1,A,Z,a 34 3] := by
    rw [take_succ_getD (Q 34) 3 (by have := hlen 34 (by decide); omega),
      h34] <;> rfl
  have p32five : (Q 32).take 5=[18,a 32 1,a 32 2,a 32 3,a 32 4] := by
    have hh := five_prefix (Q 32) (by have := hlen 32 (by decide); omega)
    change (Q 32).take 5=[a 32 0,a 32 1,a 32 2,a 32 3,a 32 4] at hh
    simpa only [head32] using hh
  have e32five := caps_window_partial_edge width rows hc b hb
    32 (by decide) 5 (by decide) hw5
  change partialEdgeB 32 ((Q 32).take 5) ((Q 33).take 4)
    (c 32 5)=true at e32five
  rw [p32five,p33four] at e32five
  have g32five := partial_bounds 32 _ _ _ e32five
  have e33four := caps_window_partial_edge width rows hc b hb
    33 (by decide) 4 (by decide) hw4
  change partialEdgeB 33 ((Q 33).take 4) ((Q 34).take 4)
    (c 33 4)=true at e33four
  rw [p33four,p34four] at e33four
  have g33four := partial_bounds 33 _ _ _ e33four
  rcases alternatives with ⟨hA,hZ,hsecond,hthird,_⟩ | ⟨hA,hZ,hsecond,hthird,_⟩
  · have physical32 : partialEdgeB 32
        [18,a 32 1,a 32 2,a 32 3,a 32 4] [10,3,6,a 33 3] (c 32 5)=true := by
      simpa only [hsecond,hthird] using e32five
    have upper33 := phase32_three_six_fourth_upper
      (a 32 1) (a 32 2) (a 32 3) (a 32 4) (c 32 5) (a 33 3)
      (g32five.1 _ (by simp)) (g32five.1 _ (by simp))
      (g32five.1 _ (by simp)) (g32five.1 _ (by simp)) g32five.2 physical32
    have physical33 : partialEdgeB 33
        [10,3,6,a 33 3] [1,7,13,a 34 3] (c 33 4)=true := by
      simpa only [hA,hZ,hsecond,hthird] using e33four
    have upper34 := phase33_three_six_fourth_upper (a 33 3) (c 33 4) (a 34 3)
      upper33 g33four.2 physical33
    exact Or.inl ⟨hA,hZ,upper34⟩
  · have physical32 : partialEdgeB 32
        [18,a 32 1,a 32 2,a 32 3,a 32 4] [10,7,12,a 33 3] (c 32 5)=true := by
      simpa only [hsecond,hthird] using e32five
    have lower33 := phase32_seven_twelve_fourth_lower
      (a 32 1) (a 32 2) (a 32 3) (a 32 4) (c 32 5) (a 33 3)
      (g32five.1 _ (by simp)) (g32five.1 _ (by simp))
      (g32five.1 _ (by simp)) (g32five.1 _ (by simp)) g32five.2 physical32
    have physical33 : partialEdgeB 33
        [10,7,12,a 33 3] [1,16,4,a 34 3] (c 33 4)=true := by
      simpa only [hA,hZ,hsecond,hthird] using e33four
    have domain34 := phase33_seven_twelve_fourth_domain (a 33 3) (c 33 4) (a 34 3)
      (g33four.1 _ (by simp)) g33four.2 lower33 physical33
    exact Or.inr ⟨hA,hZ,domain34⟩

/-- Original34 prefix [1,7,13] has fourth coefficient at most9.
The actual33 fourth is at most14 by its SAME moving32 predecessor. -/
theorem caps_phase34_seven_thirteen_fourth_le_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h34 : (rows.getD (b+34) []).take 3=[1,7,13]) :
    (rows.getD (b+34) []).getD 3 0≤9 := by
  have h := caps_phase34_mode_bounds width rows hc b hb 7 13
    (Or.inl ⟨rfl,rfl⟩) h34
  rcases h with ⟨_,_,bound⟩ | ⟨bad,_,_⟩
  · exact bound
  · omega

/-- Original34 prefix [1,16,4] has fourth9 or at least11.
The coefficient9 wrap is retained explicitly. -/
theorem caps_phase34_sixteen_four_fourth_domain
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h34 : (rows.getD (b+34) []).take 3=[1,16,4]) :
    (rows.getD (b+34) []).getD 3 0=9 ∨
      11≤(rows.getD (b+34) []).getD 3 0 := by
  have h := caps_phase34_mode_bounds width rows hc b hb 16 4
    (Or.inr ⟨rfl,rfl⟩) h34
  rcases h with ⟨bad,_,_⟩ | ⟨_,_,bound⟩
  · omega
  · exact bound

#print axioms caps_phase34_seven_thirteen_fourth_le_nine
#print axioms caps_phase34_sixteen_four_fourth_domain
end W20ScalarT240.Terminal34SevenSixteenBounds
