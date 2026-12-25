import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal20To22Profile

/-!
The original22 prefix [18,11,15,6] forces its fifth coefficient to be at most12.
The bound uses the same original20/21 rows and their actual depth3/4/5/6
carries. No selected inlet, additional width, or later-row premise is added.
Source only: native compilation, canonical replay and endpoint audit pending.
-/
namespace W20ScalarT240.Terminal22FifteenSixFifthBound
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000


/- Seven structural helper declarations below are copied exactly from
Terminal22ThirdSixFourthBound, source bfb5ff0df06ad1adf293a9a74bf87db3312ed623.
Its mathematical bound is not imported or reproved here. -/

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

private theorem getD_at (Q : List Nat) (j : Nat) (hj : j < Q.length) :
    Q.getD j 0 = Q[j]'hj := by
  simp only [List.getD_eq_getElem?_getD, List.getD_getElem?, dif_pos hj]

private theorem high_carry_step (t : Nat) (Q : List Nat) (j : Nat)
    (hj : j < Q.length) :
    highCarry t Q j = (Q.getD j 0 + highCarry t Q (j + 1)) / 10 := by
  unfold highCarry
  rw [List.drop_eq_getElem_cons hj, List.reverse_cons, norm_append_eq,
    getD_at Q j hj]
  rfl

private theorem phase21_third_fifteen_inverse (z c : Nat)
    (hz : z≤18) (hc : c≤1) (hone : (z+c)/10=1)
    (he : z%10+(z+c)%10=15) : z=17 ∧ c=1 := by
  by_cases h9 : z=9
  · have hc1 : c=1 := by omega
    simp [h9,hc1] at he
  · have large : 10≤z := by omega
    have rz : z%10=z-10 := by omega
    have rc : (z+c)%10=z+c-10 := by omega
    rw [rz,rc] at he
    exact ⟨by omega,by omega⟩

private theorem phase21_seventeen_six_fourth_inverse (w c : Nat)
    (hw : w≤18) (hc : c≤1) (hone : (w+c)/10=1)
    (he : (w+1)%10+(w+c)%10=6) : w=12 ∧ c=1 := by
  by_cases h9 : w=9
  · have hc1 : c=1 := by omega
    simp [h9,hc1] at he
  · have large : 10≤w := by omega
    have rw0 : (w+1)%10=w-9 := by omega
    have rw1 : (w+c)%10=w+c-10 := by omega
    rw [rw0,rw1] at he
    exact ⟨by omega,by omega⟩

private theorem phase20_seventeen_fourth_inverse (w c : Nat)
    (hw : w≤18) (hc : c≤1) (hzero : (w+c)/10=0)
    (he : (w+1)%10+(9+(w+c)/10)%10=17) : w=7 := by
  have total : w+c<10 := by omega
  simp only [hzero] at he
  by_cases h9 : w=9
  · simp [h9] at he
  · have small : w+1<10 := by omega
    rw [Nat.mod_eq_of_lt small] at he
    omega

private theorem phase20_seven_twelve_fifth_domain (v c : Nat)
    (hv : v≤18) (hc : c≤1)
    (he : v%10+(7+(v+c)/10)%10=12) : v=5 ∨ v=14 := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase20_five_fourteen_next_upper (p v l c V : Nat)
    (hp : p=5 ∨ p=14) (hv : v≤18) (hc : c≤1)
    (he : (v+l)%10+(p+(v+c)/10)%10=V) : V≤15 := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases hp with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase21_twelve_next_upper (v c V : Nat)
    (hv : v≤15) (hc : c≤1) (hone : (v+c)/10=1)
    (he : (v+1)%10+(v+c)%10=V) : V≤12 := by
  by_cases h9 : v=9
  · have hc1 : c=1 := by omega
    simp [h9,hc1] at he
    omega
  · have large : 10≤v := by omega
    have rv0 : (v+1)%10=v-9 := by omega
    have rv1 : (v+c)%10=v+c-10 := by omega
    rw [rv0,rv1] at he
    omega


/-- Original22 [18,11,15,6] has fifth coefficient at most12. -/
theorem caps_phase22_fifteen_six_fifth_le_twelve
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (hprefix : (rows.getD (b+22) []).take 4=[18,11,15,6]) :
    (rows.getD (b+22) []).getD 4 0≤12 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 22).take 4=[18,11,15,6] at hprefix
  change a 22 4≤12
  have history := Terminal20To22Profile.caps_phase20_to22_profile
    width rows hc b hb
  change a 20 1=15 ∧ a 20 2=9 ∧ c 20 3=0 ∧
    a 21 1=5 ∧ c 21 2=1 ∧ a 22 1=11 at history
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤22) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have append (s : Nat) (hs : s≤22) (k : Nat) (hk : k<6) :
      (Q s).take (k+1)=(Q s).take k++[a s k] :=
    take_succ_getD (Q s) k (by have := hlen s hs; omega)
  have heads : a 20 0=12 ∧ a 21 0=9 := by
    have h20 := caps_head_bulk_except45 width rows hc (b+20) (by omega) (by omega)
    have h21 := caps_head_bulk_except45 width rows hc (b+21) (by omega) (by omega)
    have ports :
        (leftRow (b+20)).getD (cut (b+20)%20) 0=12 ∧
        (leftRow (b+21)).getD (cut (b+21)%20) 0=9 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    exact ⟨h20.trans ports.1,h21.trans ports.2⟩
  have p20three : (Q 20).take 3=[12,15,9] := by
    have hh := three_prefix (Q 20) (by have := hlen 20 (by decide); omega)
    change (Q 20).take 3=[a 20 0,a 20 1,a 20 2] at hh
    simpa only [heads.1,history.1,history.2.1] using hh
  have p21three : (Q 21).take 3=[9,5,a 21 2] := by
    have hh := three_prefix (Q 21) (by have := hlen 21 (by decide); omega)
    change (Q 21).take 3=[a 21 0,a 21 1,a 21 2] at hh
    simpa only [heads.2,history.2.2.2.1] using hh
  have p22three : (Q 22).take 3=[18,11,15] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 3) hprefix
  have p20four : (Q 20).take 4=[12,15,9,a 20 3] := by
    rw [append 20 (by decide) 3 (by decide),p20three] <;> rfl
  have p20five : (Q 20).take 5=[12,15,9,a 20 3,a 20 4] := by
    rw [append 20 (by decide) 4 (by decide),p20four] <;> rfl
  have p20six : (Q 20).take 6=[12,15,9,a 20 3,a 20 4,a 20 5] := by
    rw [append 20 (by decide) 5 (by decide),p20five] <;> rfl
  have p21four : (Q 21).take 4=[9,5,a 21 2,a 21 3] := by
    rw [append 21 (by decide) 3 (by decide),p21three] <;> rfl
  have p21five : (Q 21).take 5=[9,5,a 21 2,a 21 3,a 21 4] := by
    rw [append 21 (by decide) 4 (by decide),p21four] <;> rfl
  have p22five : (Q 22).take 5=[18,11,15,6,a 22 4] := by
    rw [append 22 (by decide) 4 (by decide),hprefix] <;> rfl
  have e21three := caps_window_partial_edge width rows hc b hb
    21 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 21 ((Q 21).take 3) ((Q 22).take 3) (c 21 3)=true at e21three
  rw [p21three,p22three] at e21three
  have g21three := partial_bounds _ _ _ _ e21three
  have o21three := stationary_output 21 _ _ _ (by decide) e21three
  have last21three := congrArg (fun P : List Nat => P.getD 2 0) o21three
  change (a 21 2)%10+(a 21 2+c 21 3)%10=15 at last21three
  have step212 := high_carry_step (b+21) (Q 21) 2
    (by have := hlen 21 (by decide); omega)
  change c 21 2=(a 21 2+c 21 3)/10 at step212
  have one3 : (a 21 2+c 21 3)/10=1 :=
    step212.symm.trans history.2.2.2.2.1
  have pair21 := phase21_third_fifteen_inverse (a 21 2) (c 21 3)
    (g21three.1 _ (by simp)) g21three.2 one3 last21three
  have e21four := caps_window_partial_edge width rows hc b hb
    21 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 21 ((Q 21).take 4) ((Q 22).take 4) (c 21 4)=true at e21four
  rw [p21four,hprefix] at e21four
  have g21four := partial_bounds _ _ _ _ e21four
  have o21four := stationary_output 21 _ _ _ (by decide) e21four
  have last21four := congrArg (fun P : List Nat => P.getD 3 0) o21four
  change (a 21 3+(a 21 2)/10)%10+(a 21 3+c 21 4)%10=6 at last21four
  have step213 := high_carry_step (b+21) (Q 21) 3
    (by have := hlen 21 (by decide); omega)
  change c 21 3=(a 21 3+c 21 4)/10 at step213
  have one4 : (a 21 3+c 21 4)/10=1 := step213.symm.trans pair21.2
  have pair214 := phase21_seventeen_six_fourth_inverse (a 21 3) (c 21 4)
    (g21four.1 _ (by simp)) g21four.2 one4
    (by simpa only [pair21.1] using last21four)
  have e20four := caps_window_partial_edge width rows hc b hb
    20 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 20 ((Q 20).take 4) ((Q 21).take 3) (c 20 4)=true at e20four
  rw [p20four,p21three] at e20four
  have g20four := partial_bounds _ _ _ _ e20four
  have o20four := moving_output 20 _ _ _ (by decide) e20four
  have last20four := congrArg (fun P : List Nat => P.getD 2 0) o20four
  change (a 20 3+1)%10+(9+(a 20 3+c 20 4)/10)%10=a 21 2 at last20four
  have step203 := high_carry_step (b+20) (Q 20) 3
    (by have := hlen 20 (by decide); omega)
  change c 20 3=(a 20 3+c 20 4)/10 at step203
  have zero4 : (a 20 3+c 20 4)/10=0 := step203.symm.trans history.2.2.1
  have w7 : a 20 3=7 := phase20_seventeen_fourth_inverse _ _
    (g20four.1 _ (by simp)) g20four.2 zero4
    (by simpa only [pair21.1] using last20four)
  have e20five := caps_window_partial_edge width rows hc b hb
    20 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 20 ((Q 20).take 5) ((Q 21).take 4) (c 20 5)=true at e20five
  rw [p20five,p21four] at e20five
  have g20five := partial_bounds _ _ _ _ e20five
  have o20five := moving_output 20 _ _ _ (by decide) e20five
  have last20five := congrArg (fun P : List Nat => P.getD 3 0) o20five
  change (a 20 4+(a 20 3+1)/10)%10+
    (a 20 3+(a 20 4+c 20 5)/10)%10=a 21 3 at last20five
  have fifth20 : a 20 4=5 ∨ a 20 4=14 :=
    phase20_seven_twelve_fifth_domain _ _
      (g20five.1 _ (by simp)) g20five.2
      (by simpa only [w7,pair214.1] using last20five)
  have e20six := caps_window_partial_edge width rows hc b hb
    20 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 20 ((Q 20).take 6) ((Q 21).take 5) (c 20 6)=true at e20six
  rw [p20six,p21five] at e20six
  have g20six := partial_bounds _ _ _ _ e20six
  have o20six := moving_output 20 _ _ _ (by decide) e20six
  have last20six := congrArg (fun P : List Nat => P.getD 4 0) o20six
  change (a 20 5+(a 20 4+(a 20 3+1)/10)/10)%10+
    (a 20 4+(a 20 5+c 20 6)/10)%10=a 21 4 at last20six
  have upper21 : a 21 4≤15 :=
    phase20_five_fourteen_next_upper (a 20 4) (a 20 5)
      ((a 20 4+(a 20 3+1)/10)/10) (c 20 6) (a 21 4)
      fifth20 (g20six.1 _ (by simp)) g20six.2 last20six
  have e21five := caps_window_partial_edge width rows hc b hb
    21 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 21 ((Q 21).take 5) ((Q 22).take 5) (c 21 5)=true at e21five
  rw [p21five,p22five] at e21five
  have g21five := partial_bounds _ _ _ _ e21five
  have o21five := stationary_output 21 _ _ _ (by decide) e21five
  have last21five := congrArg (fun P : List Nat => P.getD 4 0) o21five
  change (a 21 4+(a 21 3+(a 21 2)/10)/10)%10+
    (a 21 4+c 21 5)%10=a 22 4 at last21five
  have step214 := high_carry_step (b+21) (Q 21) 4
    (by have := hlen 21 (by decide); omega)
  change c 21 4=(a 21 4+c 21 5)/10 at step214
  have one5 : (a 21 4+c 21 5)/10=1 := step214.symm.trans pair214.2
  exact phase21_twelve_next_upper _ _ _ upper21 g21five.2 one5
    (by simpa only [pair21.1,pair214.1] using last21five)

#print axioms caps_phase22_fifteen_six_fifth_le_twelve

end W20ScalarT240.Terminal22FifteenSixFifthBound
