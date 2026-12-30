import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal25SecondTwelve
import P196.W20ScalarT240.Terminal25ThirdProfile
import P196.W20ScalarT240.Terminal31ThirdTenEarlier
import P196.W20ScalarT240.Terminal31TenNineThirteenEarlier

/-!
Actual27/28 fifth histories forced by original31[8,10,10,9,13].
Every inlet remains the actual carry of the same original row.
Source only; compilation and canonical acceptance pending.
-/
namespace W20ScalarT240.Terminal31TenNineThirteenEarlyFifthHistory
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

private theorem three_prefix (Q : List Nat) (hQ : 3≤Q.length) :
    Q.take 3=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  rw [h3,h2,h1] <;> rfl

private theorem four_prefix (Q : List Nat) (hQ : 4≤Q.length) :
    Q.take 4=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0] := by
  rw [take_succ_getD Q 3 (by omega),three_prefix Q (by omega)] <;> rfl

private theorem phase26_fourth_four_domain (z w c : Nat)
    (hz : z=1 ∨ z=10) (hw : w≤18) (hc : c≤1)
    (he : (w+z/10)%10+(z+(w+c)/10)%10=4) :
    w=3 ∨ w=12 := by
  have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  rcases hz with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase26_three_twelve_next_lower (w v l c U : Nat)
    (hw : w=3 ∨ w=12) (hv : v≤18) (hc : c≤1)
    (he : (v+l)%10+(w+(v+c)/10)%10=U) :
    2≤U := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases hw with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase28_eleven_fourth_fifth_domain (u v c : Nat)
    (hu : u=8 ∨ u=17) (hv : v≤18) (hc : c≤1)
    (he : (v+(u+1)/10)%10+(u+(v+c)/10)%10=11) :
    (v=3 ∧ (v+c)/10=0) ∨ (v=12 ∧ (v+c)/10=1) := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases hu with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase27_fifth_zero_profile (v c V : Nat)
    (hv : v≤18) (hc : c≤1) (hz : (v+c)/10=0)
    (hV : V=3 ∨ V=12)
    (he : v%10+(v+c)%10=V) :
    (V=3 ∧ v=1 ∧ c=1) ∨ (V=12 ∧ v=6 ∧ c=0) := by
  have small : v<10 := by omega
  have total : v+c<10 := by omega
  rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt total] at he
  rcases hV with h3 | h12 <;> omega

private theorem phase27_fifth_one_profile (v c V : Nat)
    (hv : v≤18) (hc : c≤1) (ho : (v+c)/10=1)
    (hV : V=3 ∨ V=12)
    (he : v%10+(v+c)%10=V) :
    (V=3 ∧ v=11 ∧ c=1) ∨ (V=12 ∧ v=16 ∧ c=0) := by
  have notnine : v≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    simp [h9,hc1] at he
    rcases hV with h3 | h12 <;> omega
  have large : 10≤v := by omega
  have rv : v%10=v-10 := by omega
  have rc : (v+c)%10=v+c-10 := by omega
  rw [rv,rc] at he
  rcases hV with h3 | h12 <;> omega

private theorem caps_phase27_fourth_four_fifth_ge_two
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h27 : (rows.getD (b+27) []).take 4=[14,13,6,4])
    (h28third : (rows.getD (b+28) []).getD 2 0=13) :
    2≤(rows.getD (b+27) []).getD 4 0 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 27).take 4=[14,13,6,4] at h27
  change a 28 2=13 at h28third
  change 2≤a 27 4
  have profile := Terminal25ThirdProfile.caps_phase25_third_refined_profile
    width rows hc b hb (Or.inl h28third)
  change
    (a 28 2=13 ∧ a 27 2=6 ∧ c 27 3=0 ∧
      ((a 25 2=10 ∧ c 25 3=0 ∧ a 26 2=1) ∨
       (a 25 2=14 ∧ c 25 3=1 ∧ a 26 2=10))) ∨
    (a 28 2=18 ∧ a 27 2=8 ∧ c 27 3=1 ∧
      ((a 25 2=11 ∧ c 25 3=0 ∧ a 26 2=3) ∨
       (a 25 2=15 ∧ c 25 3=1 ∧ a 26 2=12))) at profile
  have zd : a 26 2=1 ∨ a 26 2=10 := by
    rcases profile with good | bad
    · rcases good.2.2.2 with one | ten
      · exact Or.inl one.2.2
      · exact Or.inr ten.2.2
    · have hh := bad.1
      omega
  have seconds := Terminal25SecondTwelve.caps_phase25_to28_seconds width rows hc b hb
  have second26 : a 26 1=5 := seconds.2.2.1
  have head26 : a 26 0=17 := by
    have hh := caps_head_bulk_except45 width rows hc (b+26) (by omega) (by omega)
    have port : (leftRow (b+26)).getD (cut (b+26)%20) 0=17 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    exact hh.trans port
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤27) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have append (s : Nat) (hs : s≤27) (k : Nat) (hk : k<5) :
      (Q s).take (k+1)=(Q s).take k++[a s k] :=
    take_succ_getD (Q s) k (by have := hlen s hs; omega)
  have p26three : (Q 26).take 3=[17,5,a 26 2] := by
    have hh := three_prefix (Q 26) (by have := hlen 26 (by decide); omega)
    change (Q 26).take 3=[a 26 0,a 26 1,a 26 2] at hh
    simpa only [head26,second26] using hh
  have p26four : (Q 26).take 4=[17,5,a 26 2,a 26 3] := by
    rw [append 26 (by decide) 3 (by decide),p26three] <;> rfl
  have p26five : (Q 26).take 5=[17,5,a 26 2,a 26 3,a 26 4] := by
    rw [append 26 (by decide) 4 (by decide),p26four] <;> rfl
  have p27five : (Q 27).take 5=[14,13,6,4,a 27 4] := by
    rw [append 27 (by decide) 4 (by decide),h27] <;> rfl
  have e4 := caps_window_partial_edge width rows hc b hb
    26 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 26 ((Q 26).take 4) ((Q 27).take 4) (c 26 4)=true at e4
  rw [p26four,h27] at e4
  have g4 := partial_bounds _ _ _ _ e4
  have o4 := stationary_output 26 _ _ _ (by decide) e4
  have last4 := congrArg (fun P : List Nat => P.getD 3 0) o4
  change (a 26 3+(a 26 2)/10)%10+
    (a 26 2+(a 26 3+c 26 4)/10)%10=4 at last4
  have wd := phase26_fourth_four_domain _ _ _ zd
    (g4.1 _ (by simp)) g4.2 last4
  have e5 := caps_window_partial_edge width rows hc b hb
    26 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 26 ((Q 26).take 5) ((Q 27).take 5) (c 26 5)=true at e5
  rw [p26five,p27five] at e5
  have g5 := partial_bounds _ _ _ _ e5
  have o5 := stationary_output 26 _ _ _ (by decide) e5
  have last5 := congrArg (fun P : List Nat => P.getD 4 0) o5
  change (a 26 4+(a 26 3+(a 26 2)/10)/10)%10+
    (a 26 3+(a 26 4+c 26 5)/10)%10=a 27 4 at last5
  exact phase26_three_twelve_next_lower _ _ _ _ _ wd
    (g5.1 _ (by simp)) g5.2 last5

/-- Original31 fifth13 permits only three correlated actual27/28 fifth
histories. The low fourth27 branch cannot have fifth1. -/
theorem caps_phase31_ten_nine_thirteen_early_fifth_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13]) :
    (((rows.getD (b+28) []).take 5=[9,7,13,8,12]) ∧
      highCarry (b+28) (rows.getD (b+28) []) 4=1 ∧
      (rows.getD (b+27) []).take 5=[14,13,6,4,6] ∧
      highCarry (b+27) (rows.getD (b+27) []) 4=0 ∧
      highCarry (b+27) (rows.getD (b+27) []) 5=0) ∨
    (((rows.getD (b+28) []).take 5=[9,7,13,17,3]) ∧
      highCarry (b+28) (rows.getD (b+28) []) 4=0 ∧
      (rows.getD (b+27) []).take 5=[14,13,6,8,11] ∧
      highCarry (b+27) (rows.getD (b+27) []) 4=1 ∧
      highCarry (b+27) (rows.getD (b+27) []) 5=1) ∨
    (((rows.getD (b+28) []).take 5=[9,7,13,17,12]) ∧
      highCarry (b+28) (rows.getD (b+28) []) 4=1 ∧
      (rows.getD (b+27) []).take 5=[14,13,6,8,16] ∧
      highCarry (b+27) (rows.getD (b+27) []) 4=1 ∧
      highCarry (b+27) (rows.getD (b+27) []) 5=0) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 31).take 5=[8,10,10,9,13] at h31
  change
    ((Q 28).take 5=[9,7,13,8,12] ∧ c 28 4=1 ∧
      (Q 27).take 5=[14,13,6,4,6] ∧ c 27 4=0 ∧ c 27 5=0) ∨
    ((Q 28).take 5=[9,7,13,17,3] ∧ c 28 4=0 ∧
      (Q 27).take 5=[14,13,6,8,11] ∧ c 27 4=1 ∧ c 27 5=1) ∨
    ((Q 28).take 5=[9,7,13,17,12] ∧ c 28 4=1 ∧
      (Q 27).take 5=[14,13,6,8,16] ∧ c 27 4=1 ∧ c 27 5=0)
  have third31 : a 31 2=10 := by
    have hh := congrArg (fun P : List Nat => P.getD 2 0) h31
    change ((Q 31).take 5).getD 2 0=10 at hh
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 2<5)] using hh
  have history := Terminal31ThirdTenEarlier.caps_phase31_third_ten_earlier_history
    width rows hc b hb third31
  have earlier := Terminal31TenNineThirteenEarlier.caps_phase31_ten_nine_thirteen_earlier_history
    width rows hc b hb h31
  have p29four : (Q 29).take 4=[17,11,12,11] := by
    rcases earlier.2.2.1 with h4 | h9
    · simpa only [List.take_take] using congrArg (List.take 4) h4
    · simpa only [List.take_take] using congrArg (List.take 4) h9
  have fourth (s : Nat) (P : List Nat) (hp : (Q s).take 4=P) :
      a s 3=P.getD 3 0 := by
    have hh := congrArg (fun R : List Nat => R.getD 3 0) hp
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 3<4)] using hh
  have basics :
      (Q 28).take 4=[9,7,13,a 28 3] ∧
      (Q 27).take 4=[14,13,6,a 27 3] ∧
      ((a 28 3=8 ∧ a 27 3=4 ∧ c 27 4=0) ∨
       (a 28 3=17 ∧ a 27 3=8 ∧ c 27 4=1)) := by
    rcases history.2.2.2 with ⟨p28,p27,hc0⟩ | ⟨p28,p27,hc1⟩
    · have h8 : a 28 3=8 := fourth 28 _ p28
      have h4 : a 27 3=4 := fourth 27 _ p27
      exact ⟨by simpa only [h8] using p28,
        by simpa only [h4] using p27,Or.inl ⟨h8,h4,hc0⟩⟩
    · have h17 : a 28 3=17 := fourth 28 _ p28
      have h8 : a 27 3=8 := fourth 27 _ p27
      exact ⟨by simpa only [h17] using p28,
        by simpa only [h8] using p27,Or.inr ⟨h17,h8,hc1⟩⟩
  obtain ⟨p28four,p27four,paired⟩ := basics
  have third28 : a 28 2=13 := by
    have hh := congrArg (fun P : List Nat => P.getD 2 0) p28four
    change ((Q 28).take 4).getD 2 0=13 at hh
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 2<4)] using hh
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤31) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have append (s : Nat) (hs : s≤31) (k : Nat) (hk : k<5) :
      (Q s).take (k+1)=(Q s).take k++[a s k] :=
    take_succ_getD (Q s) k (by have := hlen s hs; omega)
  have p28five : (Q 28).take 5=[9,7,13,a 28 3,a 28 4] := by
    rw [append 28 (by decide) 4 (by decide),p28four] <;> rfl
  have p27five : (Q 27).take 5=[14,13,6,a 27 3,a 27 4] := by
    rw [append 27 (by decide) 4 (by decide),p27four] <;> rfl
  have e28 := caps_window_partial_edge width rows hc b hb
    28 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 28 ((Q 28).take 5) ((Q 29).take 4) (c 28 5)=true at e28
  rw [p28five,p29four] at e28
  have g28 := partial_bounds _ _ _ _ e28
  have o28 := moving_output 28 _ _ _ (by decide) e28
  have last28 := congrArg (fun P : List Nat => P.getD 3 0) o28
  change (a 28 4+(a 28 3+1)/10)%10+
    (a 28 3+(a 28 4+c 28 5)/10)%10=11 at last28
  have ud : a 28 3=8 ∨ a 28 3=17 := by omega
  have domain28 := phase28_eleven_fourth_fifth_domain _ _ _ ud
    (g28.1 _ (by simp)) g28.2 last28
  have step284 := high_carry_step (b+28) (Q 28) 4
    (by have := hlen 28 (by decide); omega)
  change c 28 4=(a 28 4+c 28 5)/10 at step284
  have carry28 : (a 28 4=3 ∧ c 28 4=0) ∨
      (a 28 4=12 ∧ c 28 4=1) := by omega
  have Vd : a 28 4=3 ∨ a 28 4=12 := by omega
  have e27 := caps_window_partial_edge width rows hc b hb
    27 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 27 ((Q 27).take 5) ((Q 28).take 5) (c 27 5)=true at e27
  rw [p27five,p28five] at e27
  have g27 := partial_bounds _ _ _ _ e27
  have o27 := stationary_output 27 _ _ _ (by decide) e27
  have last27 := congrArg (fun P : List Nat => P.getD 4 0) o27
  change (a 27 4+(a 27 3)/10)%10+(a 27 4+c 27 5)%10=a 28 4 at last27
  have lowfour : (a 27 3)/10=0 := by omega
  simp only [lowfour,Nat.add_zero] at last27
  have step274 := high_carry_step (b+27) (Q 27) 4
    (by have := hlen 27 (by decide); omega)
  change c 27 4=(a 27 4+c 27 5)/10 at step274
  rcases paired with ⟨h8,h4,hc0⟩ | ⟨h17,h8,hc1⟩
  · have zero : (a 27 4+c 27 5)/10=0 := by omega
    have fifths := phase27_fifth_zero_profile _ _ _
      (g27.1 _ (by simp)) g27.2 zero Vd last27
    rcases fifths with bad | good
    · have exact27four : (Q 27).take 4=[14,13,6,4] := by
        simpa only [h4] using p27four
      have lower : 2≤a 27 4 :=
        caps_phase27_fourth_four_fifth_ge_two width rows hc b hb exact27four third28
      exact False.elim (by omega)
    · have h284 : c 28 4=1 := by omega
      left
      refine ⟨?_,h284,?_,hc0,good.2.2⟩
      · simpa only [h8,good.1] using p28five
      · simpa only [h4,good.2.1] using p27five
  · have one : (a 27 4+c 27 5)/10=1 := by omega
    have fifths := phase27_fifth_one_profile _ _ _
      (g27.1 _ (by simp)) g27.2 one Vd last27
    rcases fifths with three | twelve
    · have h284 : c 28 4=0 := by omega
      right
      left
      refine ⟨?_,h284,?_,hc1,three.2.2⟩
      · simpa only [h17,three.1] using p28five
      · simpa only [h8,three.2.1] using p27five
    · have h284 : c 28 4=1 := by omega
      right
      right
      refine ⟨?_,h284,?_,hc1,twelve.2.2⟩
      · simpa only [h17,twelve.1] using p28five
      · simpa only [h8,twelve.2.1] using p27five

#print axioms caps_phase31_ten_nine_thirteen_early_fifth_history
end W20ScalarT240.Terminal31TenNineThirteenEarlyFifthHistory
