import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal25SecondTwelve
import P196.W20ScalarT240.Terminal25ThirdProfile
import P196.W20ScalarT240.Terminal25LargeThirdFourthGate
import P196.W20ScalarT240.Terminal25FourteenThirteenEarlier
import P196.W20ScalarT240.Terminal31TenNineThirteenEarlyFifthHistory

/-!
Original31 fifth13, with actual27 fifth11, cannot use actual25 third14.
The contradiction joins the same25/26/27 output equations to the same24 row.
No independent inlet, extra width or future33 premise is added.
Complete source only; native compilation and canonical replay are pending.
-/
namespace W20ScalarT240.Terminal31ThirteenMiddleHistoryTen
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

private theorem phase24_eight_next_lower (v c V : Nat)
    (hv : v≤18) (hc : c≤1)
    (he : v%10+(8+(v+c)/10)%10=V) : 8≤V := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase26_ten_eight_fourth_domain (w c : Nat)
    (hw : w≤18) (hc : c≤1)
    (he : (w+1)%10+(10+(w+c)/10)%10=8) :
    w=7 ∨ w=16 := by
  have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase25_fourteen_fourth_fixed (w c W : Nat)
    (hw : w≤15) (hc : c≤1) (hone : (w+c)/10=1)
    (hW : W=7 ∨ W=16)
    (he : (w+1)%10+(w+c)%10=W) :
    w=13 ∧ c=0 ∧ W=7 := by
  have notnine : w≠9 := by
    intro h9
    have hc1 : c=1 := by omega
    simp [h9,hc1] at he
    rcases hW with h7 | h16 <;> omega
  have large : 10≤w := by omega
  have leftrem : (w+1)%10=w-9 := by omega
  have rightrem : (w+c)%10=w+c-10 := by omega
  rw [leftrem,rightrem] at he
  rcases hW with h7 | h16
  · exact ⟨by omega,by omega,h7⟩
  · omega

private theorem phase26_seven_fifth_eleven_domain (v c : Nat)
    (hv : v≤18) (hc : c≤1)
    (he : v%10+(7+(v+c)/10)%10=11) :
    v=4 ∨ v=13 := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase25_thirteen_small_fifth (v c V : Nat)
    (hv : v≤18) (hc : c≤1) (hzero : (v+c)/10=0)
    (hV : V=4 ∨ V=13)
    (he : (v+1)%10+(v+c)%10=V) :
    v=1 ∨ v=6 := by
  have total : v+c<10 := by omega
  by_cases h9 : v=9
  · have hc0 : c=0 := by omega
    simp [h9,hc0] at he
    rcases hV with h4 | h13 <;> omega
  · have small : v+1<10 := by omega
    rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt total] at he
    rcases hV with h4 | h13
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)

/-- The actual earlier24 prefix forces the fifth coefficient of an
original25[8,12,14,13] row to be at least8. -/
theorem caps_phase25_fourteen_thirteen_fifth_ge_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h25 : (rows.getD (b+25) []).take 4=[8,12,14,13]) :
    8≤(rows.getD (b+25) []).getD 4 0 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 25).take 4=[8,12,14,13] at h25
  change 8≤a 25 4
  have p24 : (Q 24).take 5=[14,3,18,5,8] :=
    (Terminal25FourteenThirteenEarlier.caps_phase25_fourteen_thirteen_earlier_history
      width rows hc b hb h25).1
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤25) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p24six : (Q 24).take 6=[14,3,18,5,8,a 24 5] := by
    rw [take_succ_getD (Q 24) 5 (by have := hlen 24 (by decide); omega),p24] <;> rfl
  have p25five : (Q 25).take 5=[8,12,14,13,a 25 4] := by
    rw [take_succ_getD (Q 25) 4 (by have := hlen 25 (by decide); omega),h25] <;> rfl
  have e24 := caps_window_partial_edge width rows hc b hb
    24 (by decide) 6 (by decide) hw6
  change partialEdgeB 24 ((Q 24).take 6) ((Q 25).take 5) (c 24 6)=true at e24
  rw [p24six,p25five] at e24
  have bounds := partial_bounds _ _ _ _ e24
  have out := moving_output 24 _ _ _ (by decide) e24
  have last := congrArg (fun P : List Nat => P.getD 4 0) out
  change (a 24 5)%10+(8+(a 24 5+c 24 6)/10)%10=a 25 4 at last
  exact phase24_eight_next_lower _ _ _
    (bounds.1 _ (by simp)) bounds.2 last

private theorem caps_phase27_eight_eleven_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,8,11])
    (h28third : (rows.getD (b+28) []).getD 2 0=13)
    (h25third : (rows.getD (b+25) []).getD 2 0=14) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 27).take 5=[14,13,6,8,11] at h27
  change a 28 2=13 at h28third
  change a 25 2=14 at h25third
  have profile := Terminal25ThirdProfile.caps_phase25_third_refined_profile
    width rows hc b hb (Or.inl h28third)
  have chosen : c 25 3=1 ∧ a 26 2=10 := by
    rcases profile with good | bad
    · rcases good.2.2.2 with low | high
      · have hh : a 25 2=10 := low.1
        omega
      · exact high.2
    · have hh : a 28 2=18 := bad.1
      omega
  have seconds := Terminal25SecondTwelve.caps_phase25_to28_seconds width rows hc b hb
  have second25 : a 25 1=12 := seconds.1
  have second26 : a 26 1=5 := seconds.2.2.1
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤28) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have append (s : Nat) (hs : s≤28) (k : Nat) (hk : k<5) :
      (Q s).take (k+1)=(Q s).take k++[a s k] :=
    take_succ_getD (Q s) k (by have := hlen s hs; omega)
  have heads : a 25 0=8 ∧ a 26 0=17 := by
    have h25 := caps_head_bulk_except45 width rows hc (b+25) (by omega) (by omega)
    have h26 := caps_head_bulk_except45 width rows hc (b+26) (by omega) (by omega)
    have ports :
        (leftRow (b+25)).getD (cut (b+25)%20) 0=8 ∧
        (leftRow (b+26)).getD (cut (b+26)%20) 0=17 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    exact ⟨h25.trans ports.1,h26.trans ports.2⟩
  have p25three : (Q 25).take 3=[8,12,14] := by
    have hh := three_prefix (Q 25) (by have := hlen 25 (by decide); omega)
    change (Q 25).take 3=[a 25 0,a 25 1,a 25 2] at hh
    simpa only [heads.1,second25,h25third] using hh
  have p26three : (Q 26).take 3=[17,5,10] := by
    have hh := three_prefix (Q 26) (by have := hlen 26 (by decide); omega)
    change (Q 26).take 3=[a 26 0,a 26 1,a 26 2] at hh
    simpa only [heads.2,second26,chosen.2] using hh
  have p25four : (Q 25).take 4=[8,12,14,a 25 3] := by
    rw [append 25 (by decide) 3 (by decide),p25three] <;> rfl
  have p25five : (Q 25).take 5=[8,12,14,a 25 3,a 25 4] := by
    rw [append 25 (by decide) 4 (by decide),p25four] <;> rfl
  have p26four : (Q 26).take 4=[17,5,10,a 26 3] := by
    rw [append 26 (by decide) 3 (by decide),p26three] <;> rfl
  have p26five : (Q 26).take 5=[17,5,10,a 26 3,a 26 4] := by
    rw [append 26 (by decide) 4 (by decide),p26four] <;> rfl
  have p27four : (Q 27).take 4=[14,13,6,8] := by
    simpa only [List.take_take] using congrArg (List.take 4) h27
  have e26four := caps_window_partial_edge width rows hc b hb
    26 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 26 ((Q 26).take 4) ((Q 27).take 4) (c 26 4)=true at e26four
  rw [p26four,p27four] at e26four
  have g26four := partial_bounds _ _ _ _ e26four
  have o26four := stationary_output 26 _ _ _ (by decide) e26four
  have last26four := congrArg (fun P : List Nat => P.getD 3 0) o26four
  change (a 26 3+1)%10+(10+(a 26 3+c 26 4)/10)%10=8 at last26four
  have domain26 := phase26_ten_eight_fourth_domain _ _
    (g26four.1 _ (by simp)) g26four.2 last26four
  have upper := Terminal25LargeThirdFourthGate.caps_phase25_large_third_fourth_gate
    width rows hc b hb (by change 10≤a 25 2; omega) (by change a 25 2≤17; omega)
  have upper25 : a 25 3≤15 := by
    have hh := upper.1
    change a 25 3≤a 25 2+1 at hh
    omega
  have e25four := caps_window_partial_edge width rows hc b hb
    25 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 25 ((Q 25).take 4) ((Q 26).take 4) (c 25 4)=true at e25four
  rw [p25four,p26four] at e25four
  have g25four := partial_bounds _ _ _ _ e25four
  have o25four := stationary_output 25 _ _ _ (by decide) e25four
  have last25four := congrArg (fun P : List Nat => P.getD 3 0) o25four
  change (a 25 3+1)%10+(a 25 3+c 25 4)%10=a 26 3 at last25four
  have step253 := high_carry_step (b+25) (Q 25) 3
    (by have := hlen 25 (by decide); omega)
  change c 25 3=(a 25 3+c 25 4)/10 at step253
  have one4 : (a 25 3+c 25 4)/10=1 := by omega
  have fixed := phase25_fourteen_fourth_fixed _ _ _ upper25
    g25four.2 one4 domain26 last25four
  have exact25 : (Q 25).take 4=[8,12,14,13] := by
    simpa only [fixed.1] using p25four
  have lower : 8≤a 25 4 :=
    caps_phase25_fourteen_thirteen_fifth_ge_eight width rows hc b hb exact25
  have e26five := caps_window_partial_edge width rows hc b hb
    26 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 26 ((Q 26).take 5) ((Q 27).take 5) (c 26 5)=true at e26five
  rw [p26five,h27] at e26five
  have g26five := partial_bounds _ _ _ _ e26five
  have o26five := stationary_output 26 _ _ _ (by decide) e26five
  have last26five := congrArg (fun P : List Nat => P.getD 4 0) o26five
  change (a 26 4+(a 26 3+1)/10)%10+
    (a 26 3+(a 26 4+c 26 5)/10)%10=11 at last26five
  rw [fixed.2.2] at last26five
  have fifths26 := phase26_seven_fifth_eleven_domain (a 26 4) (c 26 5)
    (g26five.1 _ (by simp)) g26five.2 (by simpa only using last26five)
  have e25five := caps_window_partial_edge width rows hc b hb
    25 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 25 ((Q 25).take 5) ((Q 26).take 5) (c 25 5)=true at e25five
  rw [p25five,p26five] at e25five
  have g25five := partial_bounds _ _ _ _ e25five
  have o25five := stationary_output 25 _ _ _ (by decide) e25five
  have last25five := congrArg (fun P : List Nat => P.getD 4 0) o25five
  change (a 25 4+(a 25 3+1)/10)%10+
    (a 25 4+c 25 5)%10=a 26 4 at last25five
  rw [fixed.1] at last25five
  have step254 := high_carry_step (b+25) (Q 25) 4
    (by have := hlen 25 (by decide); omega)
  change c 25 4=(a 25 4+c 25 5)/10 at step254
  have zero5 : (a 25 4+c 25 5)/10=0 := by omega
  have small := phase25_thirteen_small_fifth (a 25 4) (c 25 5) (a 26 4)
    (g25five.1 _ (by simp)) g25five.2 zero5 fifths26
    (by simpa only using last25five)
  omega

/-- The middle actual27/28 history under original31 fifth13 forces
actual25 third10, its actual depth3 carry0, and actual26 third1. -/
theorem caps_phase31_thirteen_middle_history_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27fifth : (rows.getD (b+27) []).getD 4 0=11) :
    (rows.getD (b+25) []).getD 2 0=10 ∧
    highCarry (b+25) (rows.getD (b+25) []) 3=0 ∧
    (rows.getD (b+26) []).getD 2 0=1 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 31).take 5=[8,10,10,9,13] at h31
  change a 27 4=11 at h27fifth
  change a 25 2=10 ∧ c 25 3=0 ∧ a 26 2=1
  have history :=
    Terminal31TenNineThirteenEarlyFifthHistory.caps_phase31_ten_nine_thirteen_early_fifth_history
      width rows hc b hb h31
  have fifth (P : List Nat) (hp : (Q 27).take 5=P) :
      a 27 4=P.getD 4 0 := by
    have hh := congrArg (fun R : List Nat => R.getD 4 0) hp
    simpa only [List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide : 4<5)] using hh
  have selected : (Q 27).take 5=[14,13,6,8,11] ∧ a 28 2=13 := by
    rcases history with first | middle | last
    · have h6 : a 27 4=6 := fifth _ first.2.2.1
      omega
    · refine ⟨middle.2.2.1,?_⟩
      have hh := congrArg (fun P : List Nat => P.getD 2 0) middle.1
      change ((Q 28).take 5).getD 2 0=13 at hh
      simpa only [List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (by decide : 2<5)] using hh
    · have h16 : a 27 4=16 := fifth _ last.2.2.1
      omega
  have profile := Terminal25ThirdProfile.caps_phase25_third_refined_profile
    width rows hc b hb (Or.inl selected.2)
  rcases profile with good | bad
  · rcases good.2.2.2 with low | high
    · exact low
    · exact False.elim (caps_phase27_eight_eleven_fourteen_excluded
        width rows hc b hb selected.1 selected.2 high.1)
  · have hh : a 28 2=18 := bad.1
    omega

#print axioms caps_phase25_fourteen_thirteen_fifth_ge_eight
#print axioms caps_phase31_thirteen_middle_history_ten
end W20ScalarT240.Terminal31ThirteenMiddleHistoryTen
