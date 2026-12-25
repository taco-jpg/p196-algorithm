import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal24SecondThree
import P196.W20ScalarT240.Terminal31ThirdTwelveEarlyFourthHistory
import P196.W20ScalarT240.Terminal31TwelveTwelveEarlyFifthHistory
import P196.W20ScalarT240.Terminal31TwelveTwelveFifth
import P196.W20ScalarT240.Terminal31TwelveTwelveSixth

/-!
A necessary upstream profile for the actual31 fourth12 branch.
Both phase25-third10 alternatives are excluded using SAME24..31 rows.
The actual31 sixth6 gives width>=7; no extra width or chosen inlet is assumed.
SOURCE ONLY: this continuation is outside all frozen/native cohorts.
-/
namespace W20ScalarT240.Terminal31TwelveTwelveUpstreamFourteen
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000


private theorem phase26_zero_sixth_domain_incompatible (z : Nat)
    (hd : z=0 ∨ z=4 ∨ z=13) (hl : z=9 ∨ 15≤z) : False := by
  omega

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

private theorem phase26_eight_seventeen_next_lower (v w k U : Nat)
    (hw : w=8 ∨ w=17) (hk : k≤1)
    (he : v%10+(w+k)%10=U) :
    7≤U := by
  have bits : k=0 ∨ k=1 := by omega
  rcases hw with h8 | h17
  · rcases bits with bit | bit <;> simp [h8,bit] at he <;> omega
  · rcases bits with bit | bit <;> simp [h17,bit] at he <;> omega

private theorem phase30_ten_fifth_domain (r v c : Nat)
    (hr : r=4 ∨ r=13) (hv : v≤18) (hc : c≤1)
    (he : (v+r/10)%10+(r+(v+c)/10)%10=10) :
    v=6 ∨ v=15 := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases hr with rfl | rfl
  · change v%10+(4+(v+c)/10)%10=10 at he
    rcases bits with bit | bit
    · simp [bit] at he
      exact Or.inl (by omega)
    · simp [bit] at he
      exact Or.inr (by omega)
  · change (v+1)%10+(13+(v+c)/10)%10=10 at he
    rcases bits with bit | bit
    · simp [bit] at he
      exact Or.inl (by omega)
    · simp [bit] at he
      exact Or.inr (by omega)

private theorem phase29_six_fifteen_inverse (y c V : Nat)
    (hy : y≤18) (hc : c≤1) (hzero : (y+c)/10=0)
    (hV : V=6 ∨ V=15)
    (he : (y+1)%10+(y+c)%10=V) :
    (y=2 ∧ c=1 ∧ V=6) ∨ (y=7 ∧ c=0 ∧ V=15) := by
  have small : y+c<10 := by omega
  rw [Nat.mod_eq_of_lt small] at he
  by_cases hs : y+1<10
  · rw [Nat.mod_eq_of_lt hs] at he
    rcases hV with h6 | h15 <;> omega
  · have ey : y=9 := by omega
    have ec : c=0 := by omega
    subst y c
    simp at he
    rcases hV with h6 | h15 <;> omega

private theorem phase28_sixteen_next_lower (x c Y : Nat)
    (hx : x≤18) (hc : c≤1)
    (he : (x+1)%10+(16+(x+c)/10)%10=Y) :
    6≤Y := by
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase28_seven_next_cases (x c : Nat)
    (hx : x≤18) (hc : c≤1)
    (he : (x+1)%10+(16+(x+c)/10)%10=7) :
    x=0 ∨ x=9 := by
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase27_eight_sixth_cases (u c X : Nat)
    (hu : u≤18) (hc : c≤1) (hz : (u+c)/10=0)
    (hX : X=0 ∨ X=9)
    (he : u%10+(u+c)%10=X) :
    u=0 ∨ u=4 := by
  have su : u<10 := by omega
  have sc : u+c<10 := by omega
  rw [Nat.mod_eq_of_lt su,Nat.mod_eq_of_lt sc] at he
  rcases hX with h0 | h9 <;> omega

private theorem phase26_eight_fifth_zero (v c : Nat)
    (hv : v≤18) (hc : c≤1)
    (he : v%10+(8+(v+c)/10)%10=8) :
    v=0 := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase26_seventeen_fifth_cases (v c : Nat)
    (hv : v≤18) (hc : c≤1)
    (he : (v+1)%10+(17+(v+c)/10)%10=8) :
    v=0 ∨ v=9 := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase25_three_fifth_inverse (s c : Nat)
    (hs : s≤18) (hc : c≤1) (hone : (s+c)/10=1)
    (he : s%10+(s+c)%10=0) :
    s=10 ∧ c=0 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> simp at he hone <;> omega

private theorem phase25_eight_fifth_small (s c V : Nat)
    (hs : s≤18) (hc : c≤1) (hzero : (s+c)/10=0)
    (hV : V=0 ∨ V=9)
    (he : s%10+(s+c)%10=V) :
    s≤4 := by
  have ss : s<10 := by omega
  have sc : s+c<10 := by omega
  rw [Nat.mod_eq_of_lt ss,Nat.mod_eq_of_lt sc] at he
  rcases hV with h0 | h9 <;> omega

private theorem phase25_thirteen_fifth_inverse (s c : Nat)
    (hs : s≤18) (hc : c≤1) (hone : (s+c)/10=1)
    (he : (s+1)%10+(s+c)%10=0) :
    s=9 ∧ c=1 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> simp at he hone <;> omega

private theorem phase24_ten_fourth_domain (z w c : Nat)
    (hz : z=9 ∨ z=18) (hw : w≤18) (hc : c≤1)
    (he : (w+z/10)%10+(z+(w+c)/10)%10=10) :
    w=1 ∨ w=10 := by
  have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  rcases hz with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase24_ten_eight_fifth_domain (z w v c : Nat)
    (hz : z=9 ∨ z=18) (hw : w=1 ∨ w=10)
    (hv : v≤18) (hc : c≤1)
    (he : (v+(w+z/10)/10)%10+(w+(v+c)/10)%10=8) :
    v=7 ∨ v=16 := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase24_ten_three_fifth_domain (z w v c : Nat)
    (hz : z=9 ∨ z=18) (hw : w=1 ∨ w=10)
    (hv : v≤18) (hc : c≤1)
    (he : (v+(w+z/10)/10)%10+(w+(v+c)/10)%10=3) :
    v=2 ∨ v=11 := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase24_seven_sixteen_lower (v W l c T : Nat)
    (hv : v=7 ∨ v=16) (hW : W≤18) (hc : c≤1)
    (he : (W+l)%10+(v+(W+c)/10)%10=T) :
    6≤T := by
  have bits : (W+c)/10=0 ∨ (W+c)/10=1 := by omega
  rcases hv with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase24_two_eleven_next_domain (v l W c : Nat)
    (hv : v=2 ∨ v=11) (hl : l≤1) (hW : W≤18) (hc : c≤1)
    (he : (W+(v+l)/10)%10+(v+(W+c)/10)%10=10) :
    W=8 ∨ W=17 := by
  have lb : l=0 ∨ l=1 := by omega
  have bits : (W+c)/10=0 ∨ (W+c)/10=1 := by omega
  rcases hv with rfl | rfl <;> rcases lb with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase26_zero_sixth_domain (z c U : Nat)
    (hz : z≤18) (hc : c≤1) (hU : U=0 ∨ U=4)
    (he : z%10+((z+c)/10)%10=U) :
    z=0 ∨ z=4 ∨ z=13 := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;>
    rcases hU with h0 | h4 <;> omega

private theorem phase25_large_zero_carry_sixth (p c Z : Nat)
    (hp : p≤18) (hc : c≤1) (hlo : 7≤p) (hzero : (p+c)/10=0)
    (he : (p+1)%10+(p+c)%10=Z) :
    Z=9 ∨ 15≤Z := by
  have spc : p+c<10 := by omega
  rw [Nat.mod_eq_of_lt spc] at he
  by_cases hs : p+1<10
  · rw [Nat.mod_eq_of_lt hs] at he
    exact Or.inr (by omega)
  · have ep : p=9 := by omega
    have ec : c=0 := by omega
    subst p c
    exact Or.inl (by simpa using he.symm)


private theorem caps_phase24_prefix_data
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+24) []).take 3=
      [14,3,(rows.getD (b+24) []).getD 2 0] ∧
    ((rows.getD (b+24) []).getD 2 0=9 ∨
      (rows.getD (b+24) []).getD 2 0=18) := by
  let Q := rows.getD (b+24) []
  have data := Terminal24SecondThree.caps_phase23_and24_profile width rows hc b hb
  have second : Q.getD 1 0=3 := data.2.2.1
  have third : Q.getD 2 0=9 ∨ Q.getD 2 0=18 := by
    rcases data.2.2.2 with h9 | h18
    · exact Or.inl h9.1
    · exact Or.inr h18
  have head : Q.getD 0 0=14 := by
    have hh := caps_head_bulk_except45 width rows hc (b+24) (by omega) (by omega)
    have port : (leftRow (b+24)).getD (cut (b+24)%20) 0=14 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    exact hh.trans port
  have hw := caps_width_six width rows hc
  have hl := (caps_head_data width rows hc (b+24) (by omega)).source_length
  have hp := three_prefix Q (by change Q.length=width at hl; omega)
  exact ⟨by simpa only [head,second] using hp,third⟩

private theorem caps_phase25_ten_fourth_predecessors
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b T : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h25 : (rows.getD (b+25) []).take 4=[8,12,10,T]) :
    ((rows.getD (b+24) []).getD 3 0=1 ∨
      (rows.getD (b+24) []).getD 3 0=10) ∧
    (T=8 → ((rows.getD (b+24) []).getD 4 0=7 ∨
      (rows.getD (b+24) []).getD 4 0=16)) ∧
    (T=3 → ((rows.getD (b+24) []).getD 4 0=2 ∨
      (rows.getD (b+24) []).getD 4 0=11)) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 25).take 4=[8,12,10,T] at h25
  change (a 24 3=1 ∨ a 24 3=10) ∧
    (T=8 → (a 24 4=7 ∨ a 24 4=16)) ∧
    (T=3 → (a 24 4=2 ∨ a 24 4=11))
  have data := caps_phase24_prefix_data width rows hc b hb
  have p24three : (Q 24).take 3=[14,3,a 24 2] := data.1
  have zd : a 24 2=9 ∨ a 24 2=18 := data.2
  have hw6 := caps_width_six width rows hc
  have hl : (Q 24).length=width :=
    (caps_head_data width rows hc (b+24) (by omega)).source_length
  have p24four : (Q 24).take 4=[14,3,a 24 2,a 24 3] := by
    rw [take_succ_getD (Q 24) 3 (by omega),p24three] <;> rfl
  have p24five : (Q 24).take 5=[14,3,a 24 2,a 24 3,a 24 4] := by
    rw [take_succ_getD (Q 24) 4 (by omega),p24four] <;> rfl
  have p25three : (Q 25).take 3=[8,12,10] := by
    simpa only [List.take_take] using congrArg (List.take 3) h25
  have e4 := caps_window_partial_edge width rows hc b hb
    24 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 24 ((Q 24).take 4) ((Q 25).take 3) (c 24 4)=true at e4
  rw [p24four,p25three] at e4
  have g4 := partial_bounds _ _ _ _ e4
  have out4 := moving_output 24 _ _ _ (by decide) e4
  have last4 := congrArg (fun P : List Nat => P.getD 2 0) out4
  change (a 24 3+(a 24 2)/10)%10+
    (a 24 2+(a 24 3+c 24 4)/10)%10=10 at last4
  have wd := phase24_ten_fourth_domain _ _ _ zd (g4.1 _ (by simp)) g4.2 last4
  have e5 := caps_window_partial_edge width rows hc b hb
    24 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 24 ((Q 24).take 5) ((Q 25).take 4) (c 24 5)=true at e5
  rw [p24five,h25] at e5
  have g5 := partial_bounds _ _ _ _ e5
  have out5 := moving_output 24 _ _ _ (by decide) e5
  have last5 := congrArg (fun P : List Nat => P.getD 3 0) out5
  change (a 24 4+(a 24 3+(a 24 2)/10)/10)%10+
    (a 24 3+(a 24 4+c 24 5)/10)%10=T at last5
  refine ⟨wd,?_,?_⟩
  · intro hT
    rw [hT] at last5
    exact phase24_ten_eight_fifth_domain _ _ _ _ zd wd
      (g5.1 _ (by simp)) g5.2 last5
  · intro hT
    rw [hT] at last5
    exact phase24_ten_three_fifth_domain _ _ _ _ zd wd
      (g5.1 _ (by simp)) g5.2 last5

private theorem caps_phase25_ten_eight_fifth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h25 : (rows.getD (b+25) []).take 4=[8,12,10,8]) :
    6≤(rows.getD (b+25) []).getD 4 0 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 25).take 4=[8,12,10,8] at h25
  change 6≤a 25 4
  have predecessors := caps_phase25_ten_fourth_predecessors width rows hc b 8 hb h25
  have vd : a 24 4=7 ∨ a 24 4=16 := predecessors.2.1 rfl
  have p24three : (Q 24).take 3=[14,3,a 24 2] :=
    (caps_phase24_prefix_data width rows hc b hb).1
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤25) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have append (s : Nat) (hs : s≤25) (k : Nat) (hk : k<6) :
      (Q s).take (k+1)=(Q s).take k++[a s k] :=
    take_succ_getD (Q s) k (by have := hlen s hs; omega)
  have p24four : (Q 24).take 4=[14,3,a 24 2,a 24 3] := by
    rw [append 24 (by decide) 3 (by decide),p24three] <;> rfl
  have p24five : (Q 24).take 5=[14,3,a 24 2,a 24 3,a 24 4] := by
    rw [append 24 (by decide) 4 (by decide),p24four] <;> rfl
  have p24six : (Q 24).take 6=[14,3,a 24 2,a 24 3,a 24 4,a 24 5] := by
    rw [append 24 (by decide) 5 (by decide),p24five] <;> rfl
  have p25five : (Q 25).take 5=[8,12,10,8,a 25 4] := by
    rw [append 25 (by decide) 4 (by decide),h25] <;> rfl
  have e24 := caps_window_partial_edge width rows hc b hb
    24 (by decide) 6 (by decide) hw6
  change partialEdgeB 24 ((Q 24).take 6) ((Q 25).take 5) (c 24 6)=true at e24
  rw [p24six,p25five] at e24
  have g24 := partial_bounds _ _ _ _ e24
  have out24 := moving_output 24 _ _ _ (by decide) e24
  have last24 := congrArg (fun P : List Nat => P.getD 4 0) out24
  change (a 24 5+(a 24 4+(a 24 3+(a 24 2)/10)/10)/10)%10+
    (a 24 4+(a 24 5+c 24 6)/10)%10=a 25 4 at last24
  exact phase24_seven_sixteen_lower _ _ _ _ _ vd
    (g24.1 _ (by simp)) g24.2 last24

private theorem caps_phase25_ten_three_ten_sixth_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw7 : 7≤width)
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,3,10]) :
    7≤(rows.getD (b+25) []).getD 5 0 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 25).take 5=[8,12,10,3,10] at h25
  change 7≤a 25 5
  have p25four : (Q 25).take 4=[8,12,10,3] := by
    simpa only [List.take_take] using congrArg (List.take 4) h25
  have predecessors := caps_phase25_ten_fourth_predecessors width rows hc b 3 hb p25four
  have wd : a 24 3=1 ∨ a 24 3=10 := predecessors.1
  have vd : a 24 4=2 ∨ a 24 4=11 := predecessors.2.2 rfl
  have data24 := caps_phase24_prefix_data width rows hc b hb
  have p24three : (Q 24).take 3=[14,3,a 24 2] := data24.1
  have zd : a 24 2=9 ∨ a 24 2=18 := data24.2
  have low4 : (a 24 3+(a 24 2)/10)/10≤1 := by
    rcases zd with z9 | z18 <;> rcases wd with w1 | w10 <;> omega
  have hlen (s : Nat) (hs : s≤25) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have append (s : Nat) (hs : s≤25) (k : Nat) (hk : k<7) :
      (Q s).take (k+1)=(Q s).take k++[a s k] :=
    take_succ_getD (Q s) k (by have := hlen s hs; omega)
  have p24four : (Q 24).take 4=[14,3,a 24 2,a 24 3] := by
    rw [append 24 (by decide) 3 (by decide),p24three] <;> rfl
  have p24five : (Q 24).take 5=[14,3,a 24 2,a 24 3,a 24 4] := by
    rw [append 24 (by decide) 4 (by decide),p24four] <;> rfl
  have p24six : (Q 24).take 6=[14,3,a 24 2,a 24 3,a 24 4,a 24 5] := by
    rw [append 24 (by decide) 5 (by decide),p24five] <;> rfl
  have p24seven : (Q 24).take 7=[14,3,a 24 2,a 24 3,a 24 4,a 24 5,a 24 6] := by
    rw [append 24 (by decide) 6 (by decide),p24six] <;> rfl
  have p25six : (Q 25).take 6=[8,12,10,3,10,a 25 5] := by
    rw [append 25 (by decide) 5 (by decide),h25] <;> rfl
  have e6 := caps_window_partial_edge width rows hc b hb
    24 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 24 ((Q 24).take 6) ((Q 25).take 5) (c 24 6)=true at e6
  rw [p24six,h25] at e6
  have g6 := partial_bounds _ _ _ _ e6
  have out6 := moving_output 24 _ _ _ (by decide) e6
  have last6 := congrArg (fun P : List Nat => P.getD 4 0) out6
  change (a 24 5+(a 24 4+(a 24 3+(a 24 2)/10)/10)/10)%10+
    (a 24 4+(a 24 5+c 24 6)/10)%10=10 at last6
  have Wd := phase24_two_eleven_next_domain _ _ _ _ vd low4
    (g6.1 _ (by simp)) g6.2 last6
  have e7 := caps_window_partial_edge width rows hc b hb
    24 (by decide) 7 (by decide) hw7
  change partialEdgeB 24 ((Q 24).take 7) ((Q 25).take 6) (c 24 7)=true at e7
  rw [p24seven,p25six] at e7
  have g7 := partial_bounds _ _ _ _ e7
  have out7 := moving_output 24 _ _ _ (by decide) e7
  have last7 := congrArg (fun P : List Nat => P.getD 5 0) out7
  change (a 24 6+(a 24 5+(a 24 4+(a 24 3+(a 24 2)/10)/10)/10)/10)%10+
    (a 24 5+(a 24 6+c 24 7)/10)%10=a 25 5 at last7
  have inlet : (a 24 6+c 24 7)/10≤1 := by
    have hb6 : a 24 6≤18 := g7.1 _ (by simp)
    have hc7 : c 24 7≤1 := g7.2
    omega
  exact phase26_eight_seventeen_next_lower _ _ _ _ Wd inlet last7


/-- The original fourth12 arm forces a single phase25/26 upstream branch.
All inlets are the high carries of the same original rows. -/
theorem caps_phase31_twelve_twelve_upstream_fourteen
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 4=[8,10,12,12])
    (hc31 : highCarry (b+31) (rows.getD (b+31) []) 4=1)
    (h33 : (rows.getD (b+33) []).take 4=[10,7,12,7])
    (hc33 : highCarry (b+33) (rows.getD (b+33) []) 4=0)
    (h34 : (rows.getD (b+34) []).getD 4 0=1 ∨
      (rows.getD (b+34) []).getD 4 0=10) :
    7≤width ∧
    (rows.getD (b+25) []).take 5=[8,12,14,13,9] ∧
    highCarry (b+25) (rows.getD (b+25) []) 5=1 ∧
    (rows.getD (b+26) []).take 5=[17,5,10,8,0] ∧
    highCarry (b+26) (rows.getD (b+26) []) 4=0 ∧
    (rows.getD (b+29) []).take 5=[17,11,13,16,7] ∧
    highCarry (b+29) (rows.getD (b+29) []) 5=0 ∧
    (rows.getD (b+30) []).take 5=[15,4,8,13,15] ∧
    ((rows.getD (b+27) []).getD 5 0=0 ∨
      (rows.getD (b+27) []).getD 5 0=4) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 31).take 4=[8,10,12,12] at h31
  change c 31 4=1 at hc31
  change (Q 33).take 4=[10,7,12,7] at h33
  change c 33 4=0 at hc33
  change a 34 4=1 ∨ a 34 4=10 at h34
  change 7≤width ∧ (Q 25).take 5=[8,12,14,13,9] ∧ c 25 5=1 ∧
    (Q 26).take 5=[17,5,10,8,0] ∧ c 26 4=0 ∧
    (Q 29).take 5=[17,11,13,16,7] ∧ c 29 5=0 ∧
    (Q 30).take 5=[15,4,8,13,15] ∧ (a 27 5=0 ∨ a 27 5=4)
  have fifth := Terminal31TwelveTwelveFifth.caps_phase31_twelve_twelve_fifth
    width rows hc b hb h31 hc31 h33
  change a 31 4=10 ∧ c 31 5=0 at fifth
  have sixth := Terminal31TwelveTwelveSixth.caps_phase31_twelve_twelve_sixth
    width rows hc b hb h31 hc31 h33 hc33 h34
  change a 31 5=6 ∧ c 31 6=0 ∧ a 33 4=5 ∧ c 33 5=0 at sixth
  have hw6 := caps_width_six width rows hc
  have hw7 : 7≤width := by
    by_cases seven : 7≤width
    · exact seven
    · have weq : width=6 := by omega
      have ht := caps_scalar_tail width rows hc (b+31) (by omega)
      rw [weq] at ht
      change a 31 5=scalar (b+31) at ht
      have values : scalar (b+31)=16 ∨ scalar (b+31)=10 ∨
          scalar (b+31)=4 := by
        rcases hb with rfl | rfl | rfl <;> decide +kernel
      have hsix := sixth.1
      omega
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤7) hw7
  have hlen (s : Nat) (hs : s≤34) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hroom (s : Nat) (hs : s≤34) : 7≤(Q s).length := by
    rw [hlen s hs]
    exact hw7
  have append (s : Nat) (hs : s≤34) (k : Nat) (hk : k<7) :
      (Q s).take (k+1)=(Q s).take k++[a s k] :=
    take_succ_getD (Q s) k (Nat.lt_of_lt_of_le hk (hroom s hs))
  have history := Terminal31TwelveTwelveEarlyFifthHistory.caps_phase31_twelve_twelve_early_fifth_history
    width rows hc b hb h31
  obtain ⟨p30four,p29four,h294,p28five,h284,p27five,h275⟩ := history
  change (Q 30).take 4=[15,4,8,13] at p30four
  change (Q 29).take 4=[17,11,13,16] at p29four
  change c 29 4=0 at h294
  change (Q 28).take 5=[9,7,13,18,16] at p28five
  change c 28 4=1 at h284
  change (Q 27).take 5=[14,13,6,9,8] at p27five
  change c 27 5=0 at h275
  have p30five : (Q 30).take 5=[15,4,8,13,a 30 4] := by
    rw [append 30 (by decide) 4 (by decide),p30four] <;> rfl
  have p29five : (Q 29).take 5=[17,11,13,16,a 29 4] := by
    rw [append 29 (by decide) 4 (by decide),p29four] <;> rfl
  have p31five : (Q 31).take 5=[8,10,12,12,10] := by
    rw [append 31 (by decide) 4 (by decide),h31,fifth.1] <;> rfl
  have e30 := caps_window_partial_edge width rows hc b hb
    30 (by decide) 5 (by decide) hw5
  change partialEdgeB 30 ((Q 30).take 5) ((Q 31).take 5) (c 30 5)=true at e30
  rw [p30five,p31five] at e30
  have g30 := partial_bounds _ _ _ _ e30
  have out30 := stationary_output 30 _ _ _ (by decide) e30
  have last30 := congrArg (fun P : List Nat => P.getD 4 0) out30
  change (a 30 4+1)%10+(13+(a 30 4+c 30 5)/10)%10=10 at last30
  have Vdomain : a 30 4=6 ∨ a 30 4=15 :=
    phase30_ten_fifth_domain 13 _ _ (Or.inr rfl)
      (g30.1 _ (by simp)) g30.2 last30
  have e29 := caps_window_partial_edge width rows hc b hb
    29 (by decide) 5 (by decide) hw5
  change partialEdgeB 29 ((Q 29).take 5) ((Q 30).take 5) (c 29 5)=true at e29
  rw [p29five,p30five] at e29
  have g29 := partial_bounds _ _ _ _ e29
  have out29 := stationary_output 29 _ _ _ (by decide) e29
  have last29 := congrArg (fun P : List Nat => P.getD 4 0) out29
  change (a 29 4+1)%10+(a 29 4+c 29 5)%10=a 30 4 at last29
  have step294 := high_carry_step (b+29) (Q 29) 4
    (Nat.lt_of_lt_of_le (by decide : 4<7) (hroom 29 (by decide)))
  change c 29 4=(a 29 4+c 29 5)/10 at step294
  have zero29 : (a 29 4+c 29 5)/10=0 := step294.symm.trans h294
  have alternatives29 := phase29_six_fifteen_inverse _ _ _
    (g29.1 _ (by simp)) g29.2 zero29 Vdomain last29
  have p28six : (Q 28).take 6=[9,7,13,18,16,a 28 5] := by
    rw [append 28 (by decide) 5 (by decide),p28five] <;> rfl
  have e28 := caps_window_partial_edge width rows hc b hb
    28 (by decide) 6 (by decide) hw6
  change partialEdgeB 28 ((Q 28).take 6) ((Q 29).take 5) (c 28 6)=true at e28
  rw [p28six,p29five] at e28
  have g28 := partial_bounds _ _ _ _ e28
  have out28 := moving_output 28 _ _ _ (by decide) e28
  have last28 := congrArg (fun P : List Nat => P.getD 4 0) out28
  change (a 28 5+1)%10+(16+(a 28 5+c 28 6)/10)%10=a 29 4 at last28
  have lower29 := phase28_sixteen_next_lower _ _ _
    (g28.1 _ (by simp)) g28.2 last28
  have actual29 : a 29 4=7 ∧ c 29 5=0 ∧ a 30 4=15 := by
    rcases alternatives29 with bad | good
    · have impossible : 6≤2 := bad.1 ▸ lower29
      exact False.elim ((by decide : ¬ (6≤2)) impossible)
    · exact good
  have last28seven := last28
  rw [actual29.1] at last28seven
  have Xdomain : a 28 5=0 ∨ a 28 5=9 :=
    phase28_seven_next_cases _ _ (g28.1 _ (by simp)) g28.2 last28seven
  have p27six : (Q 27).take 6=[14,13,6,9,8,a 27 5] := by
    rw [append 27 (by decide) 5 (by decide),p27five] <;> rfl
  have e27 := caps_window_partial_edge width rows hc b hb
    27 (by decide) 6 (by decide) hw6
  change partialEdgeB 27 ((Q 27).take 6) ((Q 28).take 6) (c 27 6)=true at e27
  rw [p27six,p28six] at e27
  have g27 := partial_bounds _ _ _ _ e27
  have out27 := stationary_output 27 _ _ _ (by decide) e27
  have last27 := congrArg (fun P : List Nat => P.getD 5 0) out27
  change (a 27 5)%10+(a 27 5+c 27 6)%10=a 28 5 at last27
  have step275 := high_carry_step (b+27) (Q 27) 5
    (Nat.lt_of_lt_of_le (by decide : 5<7) (hroom 27 (by decide)))
  change c 27 5=(a 27 5+c 27 6)/10 at step275
  have zero27 : (a 27 5+c 27 6)/10=0 := step275.symm.trans h275
  have Udomain : a 27 5=0 ∨ a 27 5=4 :=
    phase27_eight_sixth_cases _ _ _ (g27.1 _ (by simp)) g27.2
      zero27 Xdomain last27
  have third31 : (rows.getD (b+31) []).getD 2 0=12 := by
    have hh := h31
    rw [four_prefix (Q 31) (Nat.le_trans (by decide : 4≤7) (hroom 31 (by decide)))] at hh
    exact congrArg (fun P : List Nat => P.getD 2 0) hh
  have early := Terminal31ThirdTwelveEarlyFourthHistory.caps_phase31_third_twelve_early_fourth_history
    width rows hc b hb third31
  rcases early.2.2.2.2.2 with A | B | C


  · obtain ⟨p25four,h253,h254,p26four,h263⟩ := A
    change (Q 25).take 4=[8,12,10,3] at p25four
    change c 25 4=1 at h254
    change (Q 26).take 4=[17,5,1,8] at p26four
    have p25five : (Q 25).take 5=[8,12,10,3,a 25 4] := by
      rw [append 25 (by decide) 4 (by decide),p25four] <;> rfl
    have p26five : (Q 26).take 5=[17,5,1,8,a 26 4] := by
      rw [append 26 (by decide) 4 (by decide),p26four] <;> rfl
    have e26 := caps_window_partial_edge width rows hc b hb
      26 (by decide) 5 (by decide) hw5
    change partialEdgeB 26 ((Q 26).take 5) ((Q 27).take 5) (c 26 5)=true at e26
    rw [p26five,p27five] at e26
    have g26 := partial_bounds _ _ _ _ e26
    have out26 := stationary_output 26 _ _ _ (by decide) e26
    have last26 := congrArg (fun P : List Nat => P.getD 4 0) out26
    change (a 26 4)%10+(8+(a 26 4+c 26 5)/10)%10=8 at last26
    have vzero : a 26 4=0 :=
      phase26_eight_fifth_zero _ _ (g26.1 _ (by simp)) g26.2 last26
    have e25 := caps_window_partial_edge width rows hc b hb
      25 (by decide) 5 (by decide) hw5
    change partialEdgeB 25 ((Q 25).take 5) ((Q 26).take 5) (c 25 5)=true at e25
    rw [p25five,p26five] at e25
    have g25 := partial_bounds _ _ _ _ e25
    have out25 := stationary_output 25 _ _ _ (by decide) e25
    have last25 := congrArg (fun P : List Nat => P.getD 4 0) out25
    change (a 25 4)%10+(a 25 4+c 25 5)%10=a 26 4 at last25
    rw [vzero] at last25
    have step254 := high_carry_step (b+25) (Q 25) 4
      (Nat.lt_of_lt_of_le (by decide : 4<7) (hroom 25 (by decide)))
    change c 25 4=(a 25 4+c 25 5)/10 at step254
    have one25 : (a 25 4+c 25 5)/10=1 := step254.symm.trans h254
    have actual25 := phase25_three_fifth_inverse _ _
      (g25.1 _ (by simp)) g25.2 one25 last25
    have p25fiveExact : (Q 25).take 5=[8,12,10,3,10] := by
      simpa only [actual25.1] using p25five
    have lower25 : 7≤a 25 5 :=
      caps_phase25_ten_three_ten_sixth_lower width rows hc b hb hw7 p25fiveExact
    have p25six : (Q 25).take 6=[8,12,10,3,10,a 25 5] := by
      rw [append 25 (by decide) 5 (by decide),p25fiveExact] <;> rfl
    have p26fiveExact : (Q 26).take 5=[17,5,1,8,0] := by
      simpa only [vzero] using p26five
    have p26six : (Q 26).take 6=[17,5,1,8,0,a 26 5] := by
      rw [append 26 (by decide) 5 (by decide),p26fiveExact] <;> rfl
    have e26six := caps_window_partial_edge width rows hc b hb
      26 (by decide) 6 (by decide) hw6
    change partialEdgeB 26 ((Q 26).take 6) ((Q 27).take 6) (c 26 6)=true at e26six
    rw [p26six,p27six] at e26six
    have g26six := partial_bounds _ _ _ _ e26six
    have out26six := stationary_output 26 _ _ _ (by decide) e26six
    have last26six := congrArg (fun P : List Nat => P.getD 5 0) out26six
    change (a 26 5)%10+(0+(a 26 5+c 26 6)/10)%10=a 27 5 at last26six
    simp only [Nat.zero_add] at last26six
    have Zdomain := phase26_zero_sixth_domain _ _ _
      (g26six.1 _ (by simp)) g26six.2 Udomain last26six
    have e25six := caps_window_partial_edge width rows hc b hb
      25 (by decide) 6 (by decide) hw6
    change partialEdgeB 25 ((Q 25).take 6) ((Q 26).take 6) (c 25 6)=true at e25six
    rw [p25six,p26six] at e25six
    have g25six := partial_bounds _ _ _ _ e25six
    have out25six := stationary_output 25 _ _ _ (by decide) e25six
    have last25six := congrArg (fun P : List Nat => P.getD 5 0) out25six
    change (a 25 5+1)%10+(a 25 5+c 25 6)%10=a 26 5 at last25six
    have step255 := high_carry_step (b+25) (Q 25) 5
      (Nat.lt_of_lt_of_le (by decide : 5<7) (hroom 25 (by decide)))
    change c 25 5=(a 25 5+c 25 6)/10 at step255
    have zero25 : (a 25 5+c 25 6)/10=0 := step255.symm.trans actual25.2
    have Zlower := phase25_large_zero_carry_sixth _ _ _
      (g25six.1 _ (by simp)) g25six.2 lower25 zero25 last25six
    exact False.elim (phase26_zero_sixth_domain_incompatible _ Zdomain Zlower)
  · obtain ⟨p25four,h253,h254,p26four,h263⟩ := B
    change (Q 25).take 4=[8,12,10,8] at p25four
    change c 25 4=0 at h254
    change (Q 26).take 4=[17,5,1,17] at p26four
    have p25five : (Q 25).take 5=[8,12,10,8,a 25 4] := by
      rw [append 25 (by decide) 4 (by decide),p25four] <;> rfl
    have p26five : (Q 26).take 5=[17,5,1,17,a 26 4] := by
      rw [append 26 (by decide) 4 (by decide),p26four] <;> rfl
    have e26 := caps_window_partial_edge width rows hc b hb
      26 (by decide) 5 (by decide) hw5
    change partialEdgeB 26 ((Q 26).take 5) ((Q 27).take 5) (c 26 5)=true at e26
    rw [p26five,p27five] at e26
    have g26 := partial_bounds _ _ _ _ e26
    have out26 := stationary_output 26 _ _ _ (by decide) e26
    have last26 := congrArg (fun P : List Nat => P.getD 4 0) out26
    change (a 26 4+1)%10+(17+(a 26 4+c 26 5)/10)%10=8 at last26
    have Vdomain := phase26_seventeen_fifth_cases _ _
      (g26.1 _ (by simp)) g26.2 last26
    have e25 := caps_window_partial_edge width rows hc b hb
      25 (by decide) 5 (by decide) hw5
    change partialEdgeB 25 ((Q 25).take 5) ((Q 26).take 5) (c 25 5)=true at e25
    rw [p25five,p26five] at e25
    have g25 := partial_bounds _ _ _ _ e25
    have out25 := stationary_output 25 _ _ _ (by decide) e25
    have last25 := congrArg (fun P : List Nat => P.getD 4 0) out25
    change (a 25 4)%10+(a 25 4+c 25 5)%10=a 26 4 at last25
    have step254 := high_carry_step (b+25) (Q 25) 4
      (Nat.lt_of_lt_of_le (by decide : 4<7) (hroom 25 (by decide)))
    change c 25 4=(a 25 4+c 25 5)/10 at step254
    have zero25 : (a 25 4+c 25 5)/10=0 := step254.symm.trans h254
    have upper25 := phase25_eight_fifth_small _ _ _
      (g25.1 _ (by simp)) g25.2 zero25 Vdomain last25
    have lower25 : 6≤a 25 4 :=
      caps_phase25_ten_eight_fifth_lower width rows hc b hb p25four
    have impossible : 6≤4 := Nat.le_trans lower25 upper25
    exact False.elim ((by decide : ¬ (6≤4)) impossible)
  · obtain ⟨p25four,h253,h254,p26four,h263⟩ := C
    change (Q 25).take 4=[8,12,14,13] at p25four
    change c 25 4=1 at h254
    change (Q 26).take 4=[17,5,10,8] at p26four
    have p25five : (Q 25).take 5=[8,12,14,13,a 25 4] := by
      rw [append 25 (by decide) 4 (by decide),p25four] <;> rfl
    have p26five : (Q 26).take 5=[17,5,10,8,a 26 4] := by
      rw [append 26 (by decide) 4 (by decide),p26four] <;> rfl
    have e26 := caps_window_partial_edge width rows hc b hb
      26 (by decide) 5 (by decide) hw5
    change partialEdgeB 26 ((Q 26).take 5) ((Q 27).take 5) (c 26 5)=true at e26
    rw [p26five,p27five] at e26
    have g26 := partial_bounds _ _ _ _ e26
    have out26 := stationary_output 26 _ _ _ (by decide) e26
    have last26 := congrArg (fun P : List Nat => P.getD 4 0) out26
    change (a 26 4)%10+(8+(a 26 4+c 26 5)/10)%10=8 at last26
    have vzero : a 26 4=0 :=
      phase26_eight_fifth_zero _ _ (g26.1 _ (by simp)) g26.2 last26
    have e25 := caps_window_partial_edge width rows hc b hb
      25 (by decide) 5 (by decide) hw5
    change partialEdgeB 25 ((Q 25).take 5) ((Q 26).take 5) (c 25 5)=true at e25
    rw [p25five,p26five] at e25
    have g25 := partial_bounds _ _ _ _ e25
    have out25 := stationary_output 25 _ _ _ (by decide) e25
    have last25 := congrArg (fun P : List Nat => P.getD 4 0) out25
    change (a 25 4+1)%10+(a 25 4+c 25 5)%10=a 26 4 at last25
    rw [vzero] at last25
    have step254 := high_carry_step (b+25) (Q 25) 4
      (Nat.lt_of_lt_of_le (by decide : 4<7) (hroom 25 (by decide)))
    change c 25 4=(a 25 4+c 25 5)/10 at step254
    have one25 : (a 25 4+c 25 5)/10=1 := step254.symm.trans h254
    have actual25 := phase25_thirteen_fifth_inverse _ _
      (g25.1 _ (by simp)) g25.2 one25 last25
    have step264 := high_carry_step (b+26) (Q 26) 4
      (Nat.lt_of_lt_of_le (by decide : 4<7) (hroom 26 (by decide)))
    change c 26 4=(a 26 4+c 26 5)/10 at step264
    have actual264 : c 26 4=0 := by
      calc
        c 26 4=(a 26 4+c 26 5)/10 := step264
        _=(c 26 5)/10 := by rw [vzero,Nat.zero_add]
        _=0 := Nat.div_eq_of_lt (Nat.lt_of_le_of_lt g26.2 (by decide : 1<10))
    refine ⟨hw7,?_,actual25.2,?_,actual264,?_,actual29.2.1,?_,Udomain⟩
    · simpa only [actual25.1] using p25five
    · simpa only [vzero] using p26five
    · simpa only [actual29.1] using p29five
    · simpa only [actual29.2.2] using p30five

#print axioms caps_phase31_twelve_twelve_upstream_fourteen
end W20ScalarT240.Terminal31TwelveTwelveUpstreamFourteen
