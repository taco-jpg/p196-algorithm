import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal34SixteenThirteenCut
import P196.W20ScalarT240.Terminal34SevenSixteenBounds
import P196.W20ScalarT240.Terminal34SevenSixFifthBounds

/-! Original36 [13,17,3,1,15] forces an exact original35 five-prefix and
five correlated alternatives for the SAME original34 five-prefix.
Six structural helpers are copied from2f7b08f6. The corrected
phase35_three_inverse is copied from2c4d7606, and
phase35_three_one_fourth from670aca9c. The first three domain derivations
inside phase34_five_domains preserve the exact arithmetic blocks of
670aca9c's phase34_eight_eleven_ten_fifth_lower.
All projected carries are their actual suffix carries at distinct depths.
SOURCE ONLY: compilation, official replay and endpoint audit remain pending. -/
namespace W20ScalarT240.Terminal36SeventeenThreeOneFifteenEarlier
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

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  rw [take_succ_getD Q 4 (by omega),four_prefix Q (by omega)] <;> rfl

private theorem phase35_three_inverse (a z c A : Nat)
    (ha : a≤18) (hz : z≤18) (hc : c≤1) (hA : A=8 ∨ A=17)
    (he : partialEdgeB 35 [6,a,z] [13,A,3] c=true) :
    (A=8 ∧ a=4 ∧ z=1 ∧ c=1) ∨ (A=17 ∧ a=8 ∧ z=11 ∧ c=1) := by
  have out := stationary_output 35 _ _ _ (by decide) he
  have e0 := congrArg (fun P : List Nat => P.getD 0 0) out
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  change 7+(6+(a+(z+c)/10)/10)%10=13 at e0
  change a%10+(a+(z+c)/10)%10=A at e1
  change (z+a/10)%10+(z+c)%10=3 at e2
  have hk : (z+c)/10≤1 := by omega
  have hj : (a+(z+c)/10)/10≤1 := by omega
  have hzero : (a+(z+c)/10)/10=0 := by
    have bits : (a+(z+c)/10)/10=0 ∨ (a+(z+c)/10)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e0
  have small : a+(z+c)/10<10 := by omega
  have asmall : a<10 := by omega
  have alow : a/10=0 := by omega
  rw [Nat.mod_eq_of_lt asmall,Nat.mod_eq_of_lt small] at e1
  rw [alow] at e2
  change z%10+(z+c)%10=3 at e2
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases bits with bit | bit
  · have zsmall : z+c<10 := by omega
    rw [Nat.mod_eq_of_lt (show z<10 by omega),Nat.mod_eq_of_lt zsmall] at e2
    rw [bit] at e1
    have hA8 : A=8 := by omega
    exact Or.inl ⟨hA8,by omega,by omega,by omega⟩
  · rw [bit] at e1
    have hA17 : A=17 := by omega
    have zlarge : 10≤z := by
      by_cases hh : 10≤z
      · exact hh
      · have hz9 : z=9 := by omega
        have hc1 : c=1 := by omega
        rw [hz9,hc1] at e2
        omega
    have zm : z%10=z-10 := by omega
    have zcm : (z+c)%10=z+c-10 := by omega
    rw [zm,zcm] at e2
    exact Or.inr ⟨hA17,by omega,by omega,by omega⟩

private theorem phase35_three_one_fourth (x c : Nat)
    (hx : x≤18) (hc : c≤1)
    (he : partialEdgeB 35 [6,8,11,x] [13,17,3,1] c=true) :
    x=10 ∧ c=0 := by
  have out := stationary_output 35 _ _ _ (by decide) he
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  change 1+(11+(x+c)/10)%10=3 at e2
  change (x+1)%10+(x+c)%10=1 at e3
  have hk : (x+c)/10≤1 := by omega
  have hone : (x+c)/10=1 := by
    have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
    rcases bits with bit | bit
    · simp [bit] at e2
    · exact bit
  have hx9 : x≠9 := by
    intro hh
    have hc1 : c=1 := by omega
    simp [hh,hc1] at e3
  have xlarge : 10≤x := by omega
  have lm : (x+1)%10=x+1-10 := by omega
  have hm : (x+c)%10=x+c-10 := by omega
  rw [lm,hm] at e3
  exact ⟨by omega,by omega⟩

private theorem phase35_fifteen_fifth_inverse (y c : Nat)
    (hy : y≤18) (hc : c≤1)
    (he : partialEdgeB 35 [6,8,11,10,y] [13,17,3,1,15] c=true) :
    y=7 ∧ c=0 := by
  have out := stationary_output 35 _ _ _ (by decide) he
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change 1+(10+(y+c)/10)%10=1 at e3
  change (y+1)%10+(y+c)%10=15 at e4
  have hk : (y+c)/10≤1 := by omega
  have hzero : (y+c)/10=0 := by
    have bits : (y+c)/10=0 ∨ (y+c)/10=1 := by omega
    rcases bits with bit | bit
    · exact bit
    · simp [bit] at e3
  have small : y+c<10 := by omega
  by_cases hy9 : y=9
  · have hc0 : c=0 := by omega
    simp [hy9,hc0] at e4
  · have ysmall : y+1<10 := by omega
    rw [Nat.mod_eq_of_lt ysmall,Nat.mod_eq_of_lt small] at e4
    exact ⟨by omega,by omega⟩

private theorem phase34_five_domains (p q r s c : Nat)
    (hp : p≤18) (hq : q≤18) (hr : r≤18) (hs : s≤18) (hc : c≤1)
    (he : partialEdgeB 34 [1,p,q,r,s] [6,8,11,10,7] c=true) :
    (p=7 ∨ p=16) ∧ (q=4 ∨ q=13) ∧ (r=6 ∨ r=15) ∧
      (s=1 ∨ s=10) := by
  have out := stationary_output 34 _ _ _ (by decide) he
  have e1 := congrArg (fun P : List Nat => P.getD 1 0) out
  have e2 := congrArg (fun P : List Nat => P.getD 2 0) out
  have e3 := congrArg (fun P : List Nat => P.getD 3 0) out
  have e4 := congrArg (fun P : List Nat => P.getD 4 0) out
  change p%10+(1+(p+(q+(r+(s+c)/10)/10)/10)/10)%10=8 at e1
  change (q+p/10)%10+(p+(q+(r+(s+c)/10)/10)/10)%10=11 at e2
  change (r+(q+p/10)/10)%10+(q+(r+(s+c)/10)/10)%10=10 at e3
  change (s+(r+(q+p/10)/10)/10)%10+(r+(s+c)/10)%10=7 at e4
  have hk : (s+c)/10≤1 := by omega
  have hj : (r+(s+c)/10)/10≤1 := by omega
  have hi : (q+(r+(s+c)/10)/10)/10≤1 := by omega
  have hh : (p+(q+(r+(s+c)/10)/10)/10)/10≤1 := by omega
  have pchoices : p=7 ∨ p=16 := by
    have bits : (p+(q+(r+(s+c)/10)/10)/10)/10=0 ∨
      (p+(q+(r+(s+c)/10)/10)/10)/10=1 := by omega
    rcases bits with bit | bit <;> simp [bit] at e1 <;> omega
  have ibits : (q+(r+(s+c)/10)/10)/10=0 ∨
    (q+(r+(s+c)/10)/10)/10=1 := by omega
  have qchoices : q=4 ∨ q=13 := by
    rcases pchoices with hp7 | hp16
    · rw [hp7] at e2
      change q%10+(7+(q+(r+(s+c)/10)/10)/10)%10=11 at e2
      rcases ibits with bit | bit <;> simp [bit] at e2 <;> omega
    · rw [hp16] at e2
      change (q+1)%10+(16+(q+(r+(s+c)/10)/10)/10)%10=11 at e2
      rcases ibits with bit | bit <;> simp [bit] at e2 <;> omega
  have jbits : (r+(s+c)/10)/10=0 ∨ (r+(s+c)/10)/10=1 := by omega
  have rchoices : r=6 ∨ r=15 := by
    rcases qchoices with hq4 | hq13
    · rw [hq4] at e3
      have lowzero : (4+p/10)/10=0 := by omega
      rw [lowzero] at e3
      change r%10+(4+(r+(s+c)/10)/10)%10=10 at e3
      rcases jbits with bit | bit <;> simp [bit] at e3 <;> omega
    · rw [hq13] at e3
      have lowone : (13+p/10)/10=1 := by omega
      rw [lowone] at e3
      change (r+1)%10+(13+(r+(s+c)/10)/10)%10=10 at e3
      rcases jbits with bit | bit <;> simp [bit] at e3 <;> omega
  have hleft : (q+p/10)/10≤1 := by omega
  have kbits : (s+c)/10=0 ∨ (s+c)/10=1 := by omega
  have schoices : s=1 ∨ s=10 := by
    rcases rchoices with hr6 | hr15
    · rw [hr6] at e4
      have lowzero : (6+(q+p/10)/10)/10=0 := by omega
      rw [lowzero] at e4
      rcases kbits with bit | bit <;> simp [bit] at e4 <;> omega
    · rw [hr15] at e4
      have lowone : (15+(q+p/10)/10)/10=1 := by omega
      rw [lowone] at e4
      rcases kbits with bit | bit <;> simp [bit] at e4 <;> omega
  exact ⟨pchoices,qchoices,rchoices,schoices⟩

/-- The residual original36 five-prefix determines its earlier original35
prefix and retains five correlated alternatives for the SAME original34. -/
theorem caps_phase36_seventeen_three_one_fifteen_earlier_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h36 : (rows.getD (b+36) []).take 5=[13,17,3,1,15]) :
    (rows.getD (b+35) []).take 5=[6,8,11,10,7] ∧
    highCarry (b+35) (rows.getD (b+35) []) 5=0 ∧
    ((rows.getD (b+34) []).take 5=[1,7,4,6,10] ∨
     (rows.getD (b+34) []).take 5=[1,7,4,15,1] ∨
     (rows.getD (b+34) []).take 5=[1,7,4,15,10] ∨
     (rows.getD (b+34) []).take 5=[1,16,4,15,1] ∨
     (rows.getD (b+34) []).take 5=[1,16,4,15,10]) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 36).take 5=[13,17,3,1,15] at h36
  change (Q 35).take 5=[6,8,11,10,7] ∧ c 35 5=0 ∧
    ((Q 34).take 5=[1,7,4,6,10] ∨
     (Q 34).take 5=[1,7,4,15,1] ∨
     (Q 34).take 5=[1,7,4,15,10] ∨
     (Q 34).take 5=[1,16,4,15,1] ∨
     (Q 34).take 5=[1,16,4,15,10])
  have hw6 := caps_width_six width rows hc
  have hw3 : 3≤width := by omega
  have hw4 : 4≤width := by omega
  have hw5 : 5≤width := by omega
  have hlen (s : Nat) (hs : s≤36) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have raw34 := caps_head_bulk_except45 width rows hc (b+34) (by omega) (by omega)
  have raw35 := caps_head_bulk_except45 width rows hc (b+35) (by omega) (by omega)
  have ports :
      (leftRow (b+34)).getD (cut (b+34)%20) 0=1 ∧
      (leftRow (b+35)).getD (cut (b+35)%20) 0=6 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head34 : a 34 0=1 := raw34.trans ports.1
  have head35 : a 35 0=6 := raw35.trans ports.2
  have p36three : (Q 36).take 3=[13,17,3] := by
    have hh := congrArg (fun P : List Nat => P.take 3) h36
    simpa [List.take_take] using hh
  have p36four : (Q 36).take 4=[13,17,3,1] := by
    have hh := congrArg (fun P : List Nat => P.take 4) h36
    simpa [List.take_take] using hh
  have p35raw : (Q 35).take 3=[6,a 35 1,a 35 2] := by
    have hh := three_prefix (Q 35) (by have := hlen 35 (by decide); omega)
    change (Q 35).take 3=[a 35 0,a 35 1,a 35 2] at hh
    simpa only [head35] using hh
  have e35three := caps_window_partial_edge width rows hc b hb
    35 (by decide) 3 (by decide) hw3
  change partialEdgeB 35 ((Q 35).take 3) ((Q 36).take 3) (c 35 3)=true at e35three
  rw [p35raw,p36three] at e35three
  have g35three := partial_bounds 35 _ _ _ e35three
  have initial := phase35_three_inverse (a 35 1) (a 35 2) (c 35 3) 17
    (g35three.1 _ (by simp)) (g35three.1 _ (by simp))
    g35three.2 (Or.inr rfl) e35three
  obtain ⟨ha8,hz11⟩ : a 35 1=8 ∧ a 35 2=11 := by
    rcases initial with ⟨bad,_,_,_⟩ | ⟨_,ha,hz,_⟩
    · omega
    · exact ⟨ha,hz⟩
  have p35three : (Q 35).take 3=[6,8,11] := by
    simpa only [ha8,hz11] using p35raw
  have p35four : (Q 35).take 4=[6,8,11,a 35 3] := by
    rw [take_succ_getD (Q 35) 3 (by have := hlen 35 (by decide); omega),
      p35three] <;> rfl
  have e35four := caps_window_partial_edge width rows hc b hb
    35 (by decide) 4 (by decide) hw4
  change partialEdgeB 35 ((Q 35).take 4) ((Q 36).take 4) (c 35 4)=true at e35four
  rw [p35four,p36four] at e35four
  have g35four := partial_bounds 35 _ _ _ e35four
  obtain ⟨hx10,hc4zero⟩ := phase35_three_one_fourth (a 35 3) (c 35 4)
    (g35four.1 _ (by simp)) g35four.2 e35four
  have p35fourExact : (Q 35).take 4=[6,8,11,10] := by
    simpa only [hx10] using p35four
  have p35five : (Q 35).take 5=[6,8,11,10,a 35 4] := by
    rw [take_succ_getD (Q 35) 4 (by have := hlen 35 (by decide); omega),
      p35fourExact] <;> rfl
  have e35five := caps_window_partial_edge width rows hc b hb
    35 (by decide) 5 (by decide) hw5
  change partialEdgeB 35 ((Q 35).take 5) ((Q 36).take 5) (c 35 5)=true at e35five
  rw [p35five,h36] at e35five
  have g35five := partial_bounds 35 _ _ _ e35five
  obtain ⟨hy7,hc5zero⟩ := phase35_fifteen_fifth_inverse (a 35 4) (c 35 5)
    (g35five.1 _ (by simp)) g35five.2 e35five
  have p35fiveExact : (Q 35).take 5=[6,8,11,10,7] := by
    simpa only [hy7] using p35five
  have p34five : (Q 34).take 5=[1,a 34 1,a 34 2,a 34 3,a 34 4] := by
    have hh := five_prefix (Q 34) (by have := hlen 34 (by decide); omega)
    change (Q 34).take 5=[a 34 0,a 34 1,a 34 2,a 34 3,a 34 4] at hh
    simpa only [head34] using hh
  have e34five := caps_window_partial_edge width rows hc b hb
    34 (by decide) 5 (by decide) hw5
  change partialEdgeB 34 ((Q 34).take 5) ((Q 35).take 5) (c 34 5)=true at e34five
  rw [p34five,p35fiveExact] at e34five
  have g34five := partial_bounds 34 _ _ _ e34five
  obtain ⟨pchoices,qchoices,rchoices,schoices⟩ :=
    phase34_five_domains (a 34 1) (a 34 2) (a 34 3) (a 34 4) (c 34 5)
      (g34five.1 _ (by simp)) (g34five.1 _ (by simp))
      (g34five.1 _ (by simp)) (g34five.1 _ (by simp)) g34five.2 e34five
  have third34 : a 34 2=4 := by
    rcases qchoices with hq4 | hq13
    · exact hq4
    · exfalso
      rcases pchoices with hp7 | hp16
      · have three34 : (Q 34).take 3=[1,7,13] := by
          have hh := congrArg (fun P : List Nat => P.take 3) p34five
          simpa [List.take_take,hp7,hq13] using hh
        have upper := Terminal34SevenSixteenBounds.caps_phase34_seven_thirteen_fourth_le_nine
          width rows hc b hb three34
        change a 34 3≤9 at upper
        have hr6 : a 34 3=6 := by omega
        have four34 : (Q 34).take 4=[1,7,13,6] := by
          have hh := congrArg (fun P : List Nat => P.take 4) p34five
          simpa [List.take_take,hp7,hq13,hr6] using hh
        have fifths := Terminal34SevenSixFifthBounds.caps_phase34_seven_thirteen_six_fifth_domain
          width rows hc b hb four34
        change a 34 4=9 ∨ 17≤a 34 4 at fifths
        omega
      · have three34 : (Q 34).take 3=[1,16,13] := by
          have hh := congrArg (fun P : List Nat => P.take 3) p34five
          simpa [List.take_take,hp16,hq13] using hh
        exact Terminal34SixteenThirteenCut.caps_phase34_prefix_ne_sixteen_thirteen
          width rows hc b hb three34
  refine ⟨p35fiveExact,hc5zero,?_⟩
  rcases pchoices with hp7 | hp16
  · rcases rchoices with hr6 | hr15
    · have four34 : (Q 34).take 4=[1,7,4,6] := by
        have hh := congrArg (fun P : List Nat => P.take 4) p34five
        simpa [List.take_take,hp7,third34,hr6] using hh
      have lower := Terminal34SevenSixFifthBounds.caps_phase34_seven_four_six_fifth_ge_four
        width rows hc b hb four34
      change 4≤a 34 4 at lower
      have hs10 : a 34 4=10 := by omega
      exact Or.inl (by simpa only [hp7,third34,hr6,hs10] using p34five)
    · rcases schoices with hs1 | hs10
      · exact Or.inr (Or.inl
          (by simpa only [hp7,third34,hr15,hs1] using p34five))
      · exact Or.inr (Or.inr (Or.inl
          (by simpa only [hp7,third34,hr15,hs10] using p34five)))
  · rcases rchoices with hr6 | hr15
    · have three34 : (Q 34).take 3=[1,16,4] := by
        have hh := congrArg (fun P : List Nat => P.take 3) p34five
        simpa [List.take_take,hp16,third34] using hh
      have fourths := Terminal34SevenSixteenBounds.caps_phase34_sixteen_four_fourth_domain
        width rows hc b hb three34
      change a 34 3=9 ∨ 11≤a 34 3 at fourths
      omega
    · rcases schoices with hs1 | hs10
      · exact Or.inr (Or.inr (Or.inr (Or.inl
          (by simpa only [hp16,third34,hr15,hs1] using p34five))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          (by simpa only [hp16,third34,hr15,hs10] using p34five))))

#print axioms caps_phase36_seventeen_three_one_fifteen_earlier_history
end W20ScalarT240.Terminal36SeventeenThreeOneFifteenEarlier
