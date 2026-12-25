import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal24SecondThree

/-!
SAME22/21 inverses and moving20 lower bound force21second5/H21(2)=1,
22second11 and20[12,15,9]/H20(3)=0 from the original caps.
Six helpers are exact sourcec04b copies. SOURCE ONLY; no tail contradiction.
-/
namespace W20ScalarT240.Terminal20To22Profile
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

private theorem two_prefix (Q : List Nat) (hQ : 2≤Q.length) :
    Q.take 2=[Q.getD 0 0,Q.getD 1 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  rw [h2,h1] <;> rfl

private theorem phase22_second_eleven_inverse (p c : Nat)
    (hp : p≤18) (hc : c≤1)
    (he : partialEdgeB 22 [18,p] [16,11] c=true) :
    p=2 ∨ p=11 := by
  have out := stationary_output 22 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change (p+1)%10+(18+(p+c)/10)%10=11 at e1
  have hk : (p+c)/10≤1 := by omega
  have bits : (p+c)/10=0 ∨ (p+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at e1 <;> omega

private theorem phase21_two_eleven_inverse (p c T : Nat)
    (hp : p≤18) (hc : c≤1) (hT : T=2 ∨ T=11)
    (he : partialEdgeB 21 [9,p] [18,T] c=true) :
    (p=1 ∧ c=0 ∧ T=2) ∨ (p=5 ∧ c=1 ∧ T=11) := by
  have out := stationary_output 21 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change 9+(9+(p+c)/10)%10=18 at e0
  change p%10+(p+c)%10=T at e1
  have hk : (p+c)/10≤1 := by omega
  have high : (p+c)/10=0 := by
    have bits : (p+c)/10=0 ∨ (p+c)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e0
  rw [Nat.mod_eq_of_lt (show p<10 by omega),
    Nat.mod_eq_of_lt (show p+c<10 by omega)] at e1
  rcases hT with h2 | h11
  · exact Or.inl ⟨by omega,by omega,h2⟩
  · exact Or.inr ⟨by omega,by omega,h11⟩

private theorem phase20_nine_second_profile (p q c T : Nat)
    (hp : p≤18) (hq : q≤18) (hc : c≤1)
    (he : partialEdgeB 20 [12,p,q] [9,T] c=true) :
    (p=6 ∧ 6≤T) ∨ (p=15 ∧ 5≤T) := by
  have out := moving_output 20 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change (p+1)%10+(12+(p+(q+c)/10)/10)%10=9 at e0
  change (q+(p+1)/10)%10+(p+(q+c)/10)%10=T at e1
  have hk : (q+c)/10≤1 := by omega
  have hj : (p+(q+c)/10)/10≤1 := by omega
  have choices : p=6 ∨ p=15 := by
    have bits : (p+(q+c)/10)/10=0 ∨ (p+(q+c)/10)/10=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at e0 <;> omega
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases choices with rfl | rfl
  · refine Or.inl ⟨rfl,?_⟩
    rcases bits with bit | bit <;> simp [bit] at e1 <;> omega
  · refine Or.inr ⟨rfl,?_⟩
    rcases bits with bit | bit <;> simp [bit] at e1 <;> omega

private theorem phase20_five_third_inverse (q c : Nat)
    (hq : q≤18) (hc : c≤1)
    (he : partialEdgeB 20 [12,15,q] [9,5] c=true) :
    q=9 ∧ c=0 := by
  have out := moving_output 20 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  change (q+1)%10+(15+(q+c)/10)%10=5 at e1
  have hk : (q+c)/10≤1 := by omega
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases bits with bit | bit
  · simp [bit] at e1
    exact ⟨by omega,by omega⟩
  · simp [bit] at e1 <;> omega

/-- Exact same20/21/22 coefficients and carries from original caps. -/
theorem caps_phase20_to22_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+20) []).getD 1 0=15 ∧
    (rows.getD (b+20) []).getD 2 0=9 ∧
    highCarry (b+20) (rows.getD (b+20) []) 3=0 ∧
    (rows.getD (b+21) []).getD 1 0=5 ∧
    highCarry (b+21) (rows.getD (b+21) []) 2=1 ∧
    (rows.getD (b+22) []).getD 1 0=11 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 20 1=15 ∧ a 20 2=9 ∧ c 20 3=0 ∧
    a 21 1=5 ∧ c 21 2=1 ∧ a 22 1=11
  have second23 := (Terminal24SecondThree.caps_phase23_and24_profile
    width rows hc b hb).1
  change a 23 1=11 at second23
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hw2 : 2≤width := by omega
  have hlen (s : Nat) (hs : s≤23) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have pairs (s : Nat) (hs : s≤23) :
      (Q s).take 2=[a s 0,a s 1] :=
    two_prefix (Q s) (by have := hlen s hs; omega)
  have hhead (s : Nat) (hs0 : 20≤s) (hs1 : s≤23) :
      a s 0=(leftRow (b+s)).getD (cut (b+s)%20) 0 :=
    caps_head_bulk_except45 width rows hc (b+s) (by omega) (by omega)
  have ports :
      (leftRow (b+20)).getD (cut (b+20)%20) 0=12 ∧
      (leftRow (b+21)).getD (cut (b+21)%20) 0=9 ∧
      (leftRow (b+22)).getD (cut (b+22)%20) 0=18 ∧
      (leftRow (b+23)).getD (cut (b+23)%20) 0=16 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head20 := (hhead 20 (by decide) (by decide)).trans ports.1
  have head21 := (hhead 21 (by decide) (by decide)).trans ports.2.1
  have head22 := (hhead 22 (by decide) (by decide)).trans ports.2.2.1
  have head23 := (hhead 23 (by decide) (by decide)).trans ports.2.2.2
  have p20 : (Q 20).take 3=[12,a 20 1,a 20 2] := by
    have hh := three_prefix (Q 20) (by have := hlen 20 (by decide); omega)
    change (Q 20).take 3=[a 20 0,a 20 1,a 20 2] at hh
    simpa only [head20] using hh
  have p21 : (Q 21).take 2=[9,a 21 1] := by
    simpa only [head21] using pairs 21 (by decide)
  have p22 : (Q 22).take 2=[18,a 22 1] := by
    simpa only [head22] using pairs 22 (by decide)
  have p23 : (Q 23).take 2=[16,11] := by
    simpa only [head23,second23] using pairs 23 (by decide)
  have edge22 := caps_window_partial_edge width rows hc b hb
    22 (by decide) 2 (by decide) hw2
  change partialEdgeB 22 ((Q 22).take 2) ((Q 23).take 2) (c 22 2)=true at edge22
  rw [p22,p23] at edge22
  have bounds22 := partial_bounds 22 _ _ _ edge22
  have choices22 := phase22_second_eleven_inverse (a 22 1) (c 22 2)
    (bounds22.1 _ (by simp)) bounds22.2 edge22
  have edge21 := caps_window_partial_edge width rows hc b hb
    21 (by decide) 2 (by decide) hw2
  change partialEdgeB 21 ((Q 21).take 2) ((Q 22).take 2) (c 21 2)=true at edge21
  rw [p21,p22] at edge21
  have bounds21 := partial_bounds 21 _ _ _ edge21
  have choices21 := phase21_two_eleven_inverse (a 21 1) (c 21 2) (a 22 1)
    (bounds21.1 _ (by simp)) bounds21.2 choices22 edge21
  have edge20 := caps_window_partial_edge width rows hc b hb
    20 (by decide) 3 (by decide) hw3
  change partialEdgeB 20 ((Q 20).take 3) ((Q 21).take 2) (c 20 3)=true at edge20
  rw [p20,p21] at edge20
  have bounds20 := partial_bounds 20 _ _ _ edge20
  have profile20 := phase20_nine_second_profile (a 20 1) (a 20 2) (c 20 3) (a 21 1)
    (bounds20.1 _ (by simp)) (bounds20.1 _ (by simp)) bounds20.2 edge20
  have actual21 : a 21 1=5 ∧ c 21 2=1 ∧ a 22 1=11 := by
    rcases choices21 with small | large
    · rcases profile20 with first | second <;> omega
    · exact large
  have second20 : a 20 1=15 := by
    rcases profile20 with first | second <;> omega
  rw [second20,actual21.1] at edge20
  have tail20 := phase20_five_third_inverse (a 20 2) (c 20 3)
    (bounds20.1 _ (by simp)) bounds20.2 edge20
  exact ⟨second20,tail20.1,tail20.2,actual21.1,actual21.2.1,actual21.2.2⟩

#print axioms caps_phase20_to22_profile
end W20ScalarT240.Terminal20To22Profile
