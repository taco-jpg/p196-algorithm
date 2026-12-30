import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.HeadDomains
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical

/-! The actual31 prefix[8,10,11,13] is impossible through the SAME
original28/29/30 history. The original30 inverse gives three necessary
actual29 shapes, each contradicted by the original moving28 equations.
Every ninth-coefficient wrap and every actual source inlet is retained.
Seven structural helpers are exact137cd64/82d074 copies; the credited
phase30_ten_eleven_domains proof is also exact137cd64. No pending
mathematical theorem is imported; only accepted foundations are used.
SOURCE ONLY: compilation, official replay and endpoint audit pending. -/
namespace W20ScalarT240.Terminal31EightTenElevenThirteenCut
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

private theorem phase30_ten_eleven_domains (a z k : Nat)
    (ha : a≤18) (hz : z≤18) (hk : k≤1)
    (e1 : (a+1)%10+(15+(a+(z+k)/10)/10)%10=10)
    (e2 : (z+(a+1)/10)%10+(a+(z+k)/10)%10=11) :
    (a=4 ∨ a=13) ∧ (z=7 ∨ z=16) := by
  have hj : (z+k)/10≤1 := by omega
  have hm : (a+(z+k)/10)/10≤1 := by omega
  have abits : (a+(z+k)/10)/10=0 ∨ (a+(z+k)/10)/10=1 := by omega
  have achoices : a=4 ∨ a=13 := by
    rcases abits with bit | bit <;> simp [bit] at e1 <;> omega
  have zbits : (z+k)/10=0 ∨ (z+k)/10=1 := by omega
  have zchoices : z=7 ∨ z=16 := by
    rcases achoices with ha4 | ha13
    · rw [ha4] at e2
      rcases zbits with bit | bit <;> simp [bit] at e2 <;> omega
    · rw [ha13] at e2
      rcases zbits with bit | bit <;> simp [bit] at e2 <;> omega
  exact ⟨achoices,zchoices⟩

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  rw [take_succ_getD Q 4 (by omega),four_prefix Q (by omega)] <;> rfl

private theorem phase30_source_domains (a z w c : Nat)
    (ha : a≤18) (hz : z≤18) (hw : w≤18) (hc : c≤1)
    (he : partialEdgeB 30 [15,a,z,w] [8,10,11,13] c=true) :
    (a=4 ∨ a=13) ∧ (z=7 ∨ z=16) ∧ (w=6 ∨ w=15) := by
  have out := stationary_output 30 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change (a+1)%10+(15+(a+(z+(w+c)/10)/10)/10)%10=10 at e1
  change (z+(a+1)/10)%10+(a+(z+(w+c)/10)/10)%10=11 at e2
  change (w+(z+(a+1)/10)/10)%10+(z+(w+c)/10)%10=13 at e3
  have hk : (w+c)/10≤1 := by omega
  have first := phase30_ten_eleven_domains a z ((w+c)/10) ha hz hk e1 e2
  have hab : (a+1)/10≤1 := by omega
  have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  have last : w=6 ∨ w=15 := by
    rcases first.2 with hz7 | hz16
    · have low : (z+(a+1)/10)/10=0 := by omega
      rw [low,hz7] at e3
      rcases bits with bit | bit <;> simp [bit] at e3 <;> omega
    · have low : (z+(a+1)/10)/10=1 := by omega
      rw [low,hz16] at e3
      rcases bits with bit | bit <;> simp [bit] at e3 <;> omega
  exact ⟨first.1,first.2,last⟩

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

private theorem phase29_necessary_cases (A B C c a z w : Nat)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hc : c≤1)
    (ha : a=4 ∨ a=13) (hz : z=7 ∨ z=16) (hw : w=6 ∨ w=15)
    (he : partialEdgeB 29 [17,A,B,C] [15,a,z,w] c=true) :
    (A=16 ∧ B≤7) ∨ (A=11 ∧ B=17) ∨
      (A=11 ∧ B=13 ∧ C≤7) := by
  have out := stationary_output 29 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 7+(17+(A+(B+(C+c)/10)/10)/10)%10=15 at e0
  change (A+1)%10+(A+(B+(C+c)/10)/10)%10=a at e1
  change (B+(A+1)/10)%10+(B+(C+c)/10)%10=z at e2
  change (C+(B+(A+1)/10)/10)%10+(C+c)%10=w at e3
  have hk : (C+c)/10≤1 := by omega
  have hj : (B+(C+c)/10)/10≤1 := by omega
  have hm : (A+(B+(C+c)/10)/10)/10≤1 := by omega
  have outer : (A+(B+(C+c)/10)/10)/10=1 := by
    have bits : (A+(B+(C+c)/10)/10)/10=0 ∨
        (A+(B+(C+c)/10)/10)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e0
    · exact bit
  have first := digit_high_one A ((B+(C+c)/10)/10) a
    hA hj outer (by omega) e1
  have pairs :
      (A=11 ∧ (B+(C+c)/10)/10=1) ∨
      (A=16 ∧ (B+(C+c)/10)/10=0) := by omega
  rcases pairs with ⟨hA11,hsecond1⟩ | ⟨hA16,hsecond0⟩
  · rw [hA11] at e2 e3
    change (B+1)%10+(B+(C+c)/10)%10=z at e2
    change (C+(B+1)/10)%10+(C+c)%10=w at e3
    have second := digit_high_one B ((C+c)/10) z
      hB hk hsecond1 (by omega) e2
    have choices : (B=13 ∧ (C+c)/10=0) ∨ B=17 := by omega
    rcases choices with ⟨hB13,hthird0⟩ | hB17
    · rw [hB13] at e3
      change (C+1)%10+(C+c)%10=w at e3
      have third := digit_high_zero C c w hC hc hthird0 (by omega) e3
      exact Or.inr (Or.inr ⟨hA11,hB13,by omega⟩)
    · exact Or.inr (Or.inl ⟨hA11,hB17⟩)
  · rw [hA16] at e2
    change (B+1)%10+(B+(C+c)/10)%10=z at e2
    have second := digit_high_zero B ((C+c)/10) z
      hB hk hsecond0 (by omega) e2
    exact Or.inl ⟨hA16,by omega⟩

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

private theorem phase28_eleven_thirteen_fourth_lower (q r s c C : Nat)
    (hq : q≤18) (hr : r≤18) (hs : s≤18) (hc : c≤1)
    (e1 : q%10+(7+(q+(r+(s+c)/10)/10)/10)%10=11)
    (e2 : (r+q/10)%10+(q+(r+(s+c)/10)/10)%10=13)
    (e3 : (s+(r+q/10)/10)%10+(r+(s+c)/10)%10=C) :
    8≤C := by
  have hk : (s+c)/10≤1 := by omega
  have data := phase28_eleven_third_data q r ((s+c)/10) 13 hq hr hk e1 e2
  rcases data.2 rfl with ⟨hq4,hr9,hk0⟩ | hr18
  · rw [hq4,hr9,hk0] at e3
    simp at e3
    omega
  · rw [hr18] at e3
    have low : (18+q/10)/10=1 := by omega
    rw [low] at e3
    have bits : (s+c)/10=0 ∨ (s+c)/10=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at e3 <;> omega

private theorem phase28_target_obstruction (p q r s c A B C : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hs : s≤18) (hc : c≤1)
    (he : partialEdgeB 28 [9,p,q,r,s] [17,A,B,C] c=true)
    (bad : (A=16 ∧ B≤7) ∨ (A=11 ∧ B=17) ∨
      (A=11 ∧ B=13 ∧ C≤7)) : False := by
  have out := moving_output 28 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change (p+1)%10+(9+(p+(q+(r+(s+c)/10)/10)/10)/10)%10=17 at e0
  have hk : (s+c)/10≤1 := by omega
  have hj : (r+(s+c)/10)/10≤1 := by omega
  have hm : (q+(r+(s+c)/10)/10)/10≤1 := by omega
  have hp7 := phase28_head_seventeen p ((q+(r+(s+c)/10)/10)/10) hp hm e0
  rw [hp7] at e1 e2 e3
  change q%10+(7+(q+(r+(s+c)/10)/10)/10)%10=A at e1
  change (r+q/10)%10+(q+(r+(s+c)/10)/10)%10=B at e2
  change (s+(r+q/10)/10)%10+(r+(s+c)/10)%10=C at e3
  rcases bad with ⟨hA16,hBsmall⟩ | ⟨hA11,hB17⟩ | ⟨hA11,hB13,hCsmall⟩
  · rw [hA16] at e1
    have bound := phase28_sixteen_third_lower q r ((s+c)/10) B hq hr hk e1 e2
    omega
  · rw [hA11] at e1
    have bound := phase28_eleven_third_data q r ((s+c)/10) B hq hr hk e1 e2
    omega
  · rw [hA11] at e1
    rw [hB13] at e2
    have bound := phase28_eleven_thirteen_fourth_lower q r s c C
      hq hr hs hc e1 e2 e3
    omega

/-- The original31 four-cell prefix [8,10,11,13] is impossible under
the original caps, independently at offsets0,80,160. -/
theorem caps_phase31_prefix_ne_eight_ten_eleven_thirteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+31) []).take 4≠[8,10,11,13] := by
  intro h31
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 31).take 4=[8,10,11,13] at h31
  have hw6 := caps_width_six width rows hc
  have hw4 : 4≤width := by omega
  have hw5 : 5≤width := by omega
  have hlen (s : Nat) (hs : s≤31) : (Q s).length=width :=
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
  have p30 : (Q 30).take 4=[15,a 30 1,a 30 2,a 30 3] := by
    have h := four_prefix (Q 30) (by have := hlen 30 (by decide); omega)
    change (Q 30).take 4=[a 30 0,a 30 1,a 30 2,a 30 3] at h
    simpa only [head30] using h
  have e30 := caps_window_partial_edge width rows hc b hb
    30 (by decide) 4 (by decide) hw4
  change partialEdgeB 30 ((Q 30).take 4) ((Q 31).take 4) (c 30 4)=true at e30
  rw [p30,h31] at e30
  have g30 := partial_bounds 30 _ _ _ e30
  have domains := phase30_source_domains (a 30 1) (a 30 2) (a 30 3) (c 30 4)
    (g30.1 _ (by simp)) (g30.1 _ (by simp)) (g30.1 _ (by simp)) g30.2 e30
  have p29 : (Q 29).take 4=[17,a 29 1,a 29 2,a 29 3] := by
    have h := four_prefix (Q 29) (by have := hlen 29 (by decide); omega)
    change (Q 29).take 4=[a 29 0,a 29 1,a 29 2,a 29 3] at h
    simpa only [head29] using h
  have e29 := caps_window_partial_edge width rows hc b hb
    29 (by decide) 4 (by decide) hw4
  change partialEdgeB 29 ((Q 29).take 4) ((Q 30).take 4) (c 29 4)=true at e29
  rw [p29,p30] at e29
  have g29 := partial_bounds 29 _ _ _ e29
  have cases29 := phase29_necessary_cases (a 29 1) (a 29 2) (a 29 3) (c 29 4)
    (a 30 1) (a 30 2) (a 30 3)
    (g29.1 _ (by simp)) (g29.1 _ (by simp)) (g29.1 _ (by simp)) g29.2
    domains.1 domains.2.1 domains.2.2 e29
  have p28 : (Q 28).take 5=[9,a 28 1,a 28 2,a 28 3,a 28 4] := by
    have h := five_prefix (Q 28) (by have := hlen 28 (by decide); omega)
    change (Q 28).take 5=[a 28 0,a 28 1,a 28 2,a 28 3,a 28 4] at h
    simpa only [head28] using h
  have e28 := caps_window_partial_edge width rows hc b hb
    28 (by decide) 5 (by decide) hw5
  change partialEdgeB 28 ((Q 28).take 5) ((Q 29).take 4) (c 28 5)=true at e28
  rw [p28,p29] at e28
  have g28 := partial_bounds 28 _ _ _ e28
  exact phase28_target_obstruction
    (a 28 1) (a 28 2) (a 28 3) (a 28 4) (c 28 5)
    (a 29 1) (a 29 2) (a 29 3)
    (g28.1 _ (by simp)) (g28.1 _ (by simp)) (g28.1 _ (by simp))
    (g28.1 _ (by simp)) g28.2 e28 cases29

#print axioms caps_phase31_prefix_ne_eight_ten_eleven_thirteen
end W20ScalarT240.Terminal31EightTenElevenThirteenCut
