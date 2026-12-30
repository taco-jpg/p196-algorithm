import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.WidthSix
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal24SecondThree
import P196.W20ScalarT240.Terminal20To22Profile
import P196.W20ScalarT240.Terminal24EighteenFourthBound

/-!
Earlier actual23/24 prefixes forced by original25[8,12,14,13].
The same original22 edge excludes the third24=9 alternatives, then
excludes fifth23=18. No selected inward carry or extra width is assumed.
Private helper identities are credited in HELPER_IDENTITY.json.
Source only: native compilation and canonical replay remain pending.
-/
namespace W20ScalarT240.Terminal25FourteenThirteenEarlier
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

private theorem phase23_third_eighteen_inverse (z c : Nat)
    (hz : z≤18) (hc : c≤1)
    (hzero : (z+c)/10=0)
    (he : (z+1)%10+(z+c)%10=18) :
    z=8 ∧ c=1 := by
  have hsmall : z+c<10 := by omega
  by_cases hz9 : z=9
  · have hc0 : c=0 := by omega
    simp [hz9,hc0] at he
  · have hz1 : z+1<10 := by omega
    rw [Nat.mod_eq_of_lt hz1,Nat.mod_eq_of_lt hsmall] at he
    exact ⟨by omega,by omega⟩

private theorem moving_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t=1) (he : partialEdgeB t Q Z c=true) :
    (partialRaw t Q c).drop 1=Z := by
  simp only [partialEdgeB,ha,if_pos,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2.2

private theorem phase24_fourteen_thirteen_fifth_domain (z w v c : Nat)
    (hz : z=9 ∨ z=18) (hw : w=5 ∨ w=14)
    (hv : v≤18) (hc : c≤1)
    (he : (v+(w+z/10)/10)%10+(w+(v+c)/10)%10=13) :
    v=8 ∨ v=17 := by
  have bits : (v+c)/10=0 ∨ (v+c)/10=1 := by omega
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase24_fourteen_fourth_fixed (z w c : Nat)
    (hz : z=9 ∨ z=18) (hw : w≤18) (hc : c≤1)
    (hupper : z=18 → w≤13)
    (he : (w+z/10)%10+(z+(w+c)/10)%10=14) :
    w=5 := by
  have bits : (w+c)/10=0 ∨ (w+c)/10=1 := by omega
  rcases hz with h9 | h18
  · subst z
    rcases bits with bit | bit <;> simp [bit] at he <;> omega
  · have upper := hupper h18
    subst z
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase23_third_nine_inverse (q c : Nat)
    (hq : q≤18) (hc : c≤1) (hzero : (q+c)/10=0)
    (he : (q+1)%10+(q+c)%10=9) :
    c=0 ∧ (q=4 ∨ q=9) := by
  have total : q+c<10 := by omega
  by_cases h9 : q=9
  · exact ⟨by omega,Or.inr h9⟩
  · have small : q+1<10 := by omega
    rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt total] at he
    exact ⟨by omega,Or.inl (by omega)⟩

private theorem phase23_small_fourth_five_cases (z w c : Nat)
    (hz : z=4 ∨ z=9) (hw : w≤18) (hc : c≤1)
    (hzero : (w+c)/10=0)
    (he : (w+(z+1)/10)%10+(w+c)%10=5) :
    (z=4 ∧ w=2 ∧ c=1) ∨ (z=9 ∧ w=2 ∧ c=0) := by
  have total : w+c<10 := by omega
  rcases hz with h4 | h9
  · subst z
    change w%10+(w+c)%10=5 at he
    have small : w<10 := by omega
    rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt total] at he
    exact Or.inl ⟨rfl,by omega,by omega⟩
  · subst z
    change (w+1)%10+(w+c)%10=5 at he
    by_cases hw9 : w=9
    · have hc0 : c=0 := by omega
      simp [hw9,hc0] at he
    · have small : w+1<10 := by omega
      rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt total] at he
      exact Or.inr ⟨rfl,by omega,by omega⟩

private theorem phase23_two_fifth_large (v c V : Nat)
    (hv : v≤18) (hc : c≤1) (hone : (v+c)/10=1)
    (hV : V=8 ∨ V=17)
    (he : v%10+(v+c)%10=V) : 14≤v := by
  by_cases h9 : v=9
  · have hc1 : c=1 := by omega
    simp [h9,hc1] at he
    rcases hV with h8 | h17 <;> omega
  · have large : 10≤v := by omega
    have rv : v%10=v-10 := by omega
    have rc : (v+c)%10=v+c-10 := by omega
    rw [rv,rc] at he
    rcases hV with h8 | h17 <;> omega

private theorem phase22_nine_fourth_lower (q r c W : Nat)
    (hq : q≤18) (hr : r≤18) (hc : c≤1)
    (e3 : (q+1)%10+(11+(q+(r+c)/10)/10)%10=9)
    (e4 : (r+(q+1)/10)%10+(q+(r+c)/10)%10=W) :
    6≤W := by
  have inner : (r+c)/10≤1 := by omega
  have outer : (q+(r+c)/10)/10=0 ∨
      (q+(r+c)/10)/10=1 := by omega
  have qdomain : q=7 ∨ q=16 := by
    rcases outer with bit | bit <;> simp [bit] at e3 <;> omega
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases qdomain with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at e4 <;> omega

private theorem phase23_eight_five_inverse (w c : Nat)
    (hw : w≤18) (hc : c≤1) (hone : (w+c)/10=1)
    (he : w%10+(w+c)%10=5) : w=12 ∧ c=1 := by
  by_cases h9 : w=9
  · have hc1 : c=1 := by omega
    simp [h9,hc1] at he
  · have large : 10≤w := by omega
    have rw0 : w%10=w-10 := by omega
    have rw1 : (w+c)%10=w+c-10 := by omega
    rw [rw0,rw1] at he
    exact ⟨by omega,by omega⟩

private theorem phase23_twelve_fifth_cases (v c V : Nat)
    (hv : v≤18) (hc : c≤1) (hone : (v+c)/10=1)
    (hV : V=8 ∨ V=17)
    (he : (v+1)%10+(v+c)%10=V) :
    (v=13 ∧ c=1 ∧ V=8) ∨ (v=18 ∧ c=0 ∧ V=17) := by
  by_cases h9 : v=9
  · have hc1 : c=1 := by omega
    simp [h9,hc1] at he
    rcases hV with h8 | h17 <;> omega
  · have large : 10≤v := by omega
    have rv : (v+1)%10=v+1-10 := by omega
    have rc : (v+c)%10=v+c-10 := by omega
    rw [rv,rc] at he
    rcases hV with h8 | h17
    · exact Or.inl ⟨by omega,by omega,h8⟩
    · exact Or.inr ⟨by omega,by omega,h17⟩

private theorem phase22_four_two_fifth_upper (q r s c V : Nat)
    (hq : q≤18) (hr : r≤18) (hs : s≤18) (hc : c≤1)
    (e3 : (q+1)%10+(11+(q+(r+(s+c)/10)/10)/10)%10=4)
    (e4 : (r+(q+1)/10)%10+(q+(r+(s+c)/10)/10)%10=2)
    (e5 : (s+(r+(q+1)/10)/10)%10+(r+(s+c)/10)%10=V) :
    V≤10 := by
  have inner : (s+c)/10≤1 := by omega
  have middle : (r+(s+c)/10)/10≤1 := by omega
  have outer : (q+(r+(s+c)/10)/10)/10=0 ∨
      (q+(r+(s+c)/10)/10)/10=1 := by omega
  have qdomain : q=2 ∨ q=11 := by
    rcases outer with bit | bit <;> simp [bit] at e3 <;> omega
  have middlebits : (r+(s+c)/10)/10=0 ∨
      (r+(s+c)/10)/10=1 := by omega
  have rdomain : r=0 ∨ (r=9 ∧ (s+c)/10=1) := by
    rcases qdomain with rfl | rfl <;>
      rcases middlebits with bit | bit <;>
      simp [bit] at e4 <;> omega
  have low : (s+(r+(q+1)/10)/10)%10≤9 := by omega
  rcases rdomain with h0 | ⟨h9,hbit⟩
  · have inner_small : (s+c)/10<10 := by omega
    have high : (r+(s+c)/10)%10≤1 := by
      simpa only [h0,Nat.zero_add,Nat.mod_eq_of_lt inner_small] using inner
    omega
  · have highzero : (r+(s+c)/10)%10=0 := by
      rw [h9,hbit]
    rw [highzero,Nat.add_zero] at e5
    omega

private theorem phase22_eight_twelve_fifth_upper (q r s c V : Nat)
    (hq : q≤18) (hr : r≤18) (hs : s≤18) (hc : c≤1)
    (e3 : (q+1)%10+(11+(q+(r+(s+c)/10)/10)/10)%10=8)
    (e4 : (r+(q+1)/10)%10+(q+(r+(s+c)/10)/10)%10=12)
    (e5 : (s+(r+(q+1)/10)/10)%10+(r+(s+c)/10)%10=V) :
    V≤16 := by
  have inner : (s+c)/10≤1 := by omega
  have middle : (r+(s+c)/10)/10≤1 := by omega
  have outer : (q+(r+(s+c)/10)/10)/10=0 ∨
      (q+(r+(s+c)/10)/10)/10=1 := by omega
  have qdomain : q=6 ∨ q=15 := by
    rcases outer with bit | bit <;> simp [bit] at e3 <;> omega
  have middlebits : (r+(s+c)/10)/10=0 ∨
      (r+(s+c)/10)/10=1 := by omega
  have rdomain : r=6 ∨ r=15 := by
    rcases qdomain with rfl | rfl <;>
      rcases middlebits with bit | bit <;>
      simp [bit] at e4 <;> omega
  have high : (r+(s+c)/10)%10≤7 := by
    have bits : (s+c)/10=0 ∨ (s+c)/10=1 := by omega
    rcases rdomain with rfl | rfl <;> rcases bits with bit | bit <;>
      simp [bit]
  have low : (s+(r+(q+1)/10)/10)%10≤9 := by omega
  omega

/-- Original25[8,12,14,13] fixes the same earlier23/24 five-prefixes.
The conclusion retains the actual source23 depth5 carry. -/
theorem caps_phase25_fourteen_thirteen_earlier_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h25 : (rows.getD (b+25) []).take 4=[8,12,14,13]) :
    (rows.getD (b+24) []).take 5=[14,3,18,5,8] ∧
    (rows.getD (b+23) []).take 5=[16,11,8,12,13] ∧
    highCarry (b+23) (rows.getD (b+23) []) 5=1 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 25).take 4=[8,12,14,13] at h25
  change (Q 24).take 5=[14,3,18,5,8] ∧
    (Q 23).take 5=[16,11,8,12,13] ∧ c 23 5=1
  have profile := Terminal24SecondThree.caps_phase23_and24_profile
    width rows hc b hb
  change a 23 1=11 ∧ c 23 2=0 ∧ a 24 1=3 ∧
    ((a 24 2=9 ∧ c 24 3=0) ∨ a 24 2=18) at profile
  have zd : a 24 2=9 ∨ a 24 2=18 := by omega
  have earlier := Terminal20To22Profile.caps_phase20_to22_profile
    width rows hc b hb
  have second22 : a 22 1=11 := earlier.2.2.2.2.2
  have hw6 := caps_width_six width rows hc
  have hlen (s : Nat) (hs : s≤25) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have append (s : Nat) (hs : s≤25) (k : Nat) (hk : k<5) :
      (Q s).take (k+1)=(Q s).take k++[a s k] :=
    take_succ_getD (Q s) k (by have := hlen s hs; omega)
  have heads :
      a 22 0=18 ∧ a 23 0=16 ∧ a 24 0=14 := by
    have h22 := caps_head_bulk_except45 width rows hc (b+22) (by omega) (by omega)
    have h23 := caps_head_bulk_except45 width rows hc (b+23) (by omega) (by omega)
    have h24 := caps_head_bulk_except45 width rows hc (b+24) (by omega) (by omega)
    have ports :
        (leftRow (b+22)).getD (cut (b+22)%20) 0=18 ∧
        (leftRow (b+23)).getD (cut (b+23)%20) 0=16 ∧
        (leftRow (b+24)).getD (cut (b+24)%20) 0=14 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    exact ⟨h22.trans ports.1,h23.trans ports.2.1,h24.trans ports.2.2⟩
  have p22three : (Q 22).take 3=[18,11,a 22 2] := by
    have hh := three_prefix (Q 22) (by have := hlen 22 (by decide); omega)
    change (Q 22).take 3=[a 22 0,a 22 1,a 22 2] at hh
    simpa only [heads.1,second22] using hh
  have p23three : (Q 23).take 3=[16,11,a 23 2] := by
    have hh := three_prefix (Q 23) (by have := hlen 23 (by decide); omega)
    change (Q 23).take 3=[a 23 0,a 23 1,a 23 2] at hh
    simpa only [heads.2.1,profile.1] using hh
  have p24three : (Q 24).take 3=[14,3,a 24 2] := by
    have hh := three_prefix (Q 24) (by have := hlen 24 (by decide); omega)
    change (Q 24).take 3=[a 24 0,a 24 1,a 24 2] at hh
    simpa only [heads.2.2,profile.2.2.1] using hh
  have p22four : (Q 22).take 4=[18,11,a 22 2,a 22 3] := by
    rw [append 22 (by decide) 3 (by decide),p22three] <;> rfl
  have p22five : (Q 22).take 5=[18,11,a 22 2,a 22 3,a 22 4] := by
    rw [append 22 (by decide) 4 (by decide),p22four] <;> rfl
  have p23four : (Q 23).take 4=[16,11,a 23 2,a 23 3] := by
    rw [append 23 (by decide) 3 (by decide),p23three] <;> rfl
  have p23five : (Q 23).take 5=[16,11,a 23 2,a 23 3,a 23 4] := by
    rw [append 23 (by decide) 4 (by decide),p23four] <;> rfl
  have p24four : (Q 24).take 4=[14,3,a 24 2,a 24 3] := by
    rw [append 24 (by decide) 3 (by decide),p24three] <;> rfl
  have p24five : (Q 24).take 5=[14,3,a 24 2,a 24 3,a 24 4] := by
    rw [append 24 (by decide) 4 (by decide),p24four] <;> rfl
  have p25three : (Q 25).take 3=[8,12,14] := by
    simpa only [List.take_take] using congrArg (List.take 3) h25
  have e24four := caps_window_partial_edge width rows hc b hb
    24 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 24 ((Q 24).take 4) ((Q 25).take 3) (c 24 4)=true at e24four
  rw [p24four,p25three] at e24four
  have g24four := partial_bounds _ _ _ _ e24four
  have o24four := moving_output 24 _ _ _ (by decide) e24four
  have last24four := congrArg (fun P : List Nat => P.getD 2 0) o24four
  change (a 24 3+(a 24 2)/10)%10+
    (a 24 2+(a 24 3+c 24 4)/10)%10=14 at last24four
  have conditional_upper : a 24 2=18 → a 24 3≤13 := by
    intro h18
    exact Terminal24EighteenFourthBound.caps_phase24_third_eighteen_fourth_le_thirteen
      width rows hc b hb h18
  have w24 : a 24 3=5 := phase24_fourteen_fourth_fixed _ _ _ zd
    (g24four.1 _ (by simp)) g24four.2 conditional_upper last24four
  have e24five := caps_window_partial_edge width rows hc b hb
    24 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 24 ((Q 24).take 5) ((Q 25).take 4) (c 24 5)=true at e24five
  rw [p24five,h25] at e24five
  have g24five := partial_bounds _ _ _ _ e24five
  have o24five := moving_output 24 _ _ _ (by decide) e24five
  have last24five := congrArg (fun P : List Nat => P.getD 3 0) o24five
  change (a 24 4+(a 24 3+(a 24 2)/10)/10)%10+
    (a 24 3+(a 24 4+c 24 5)/10)%10=13 at last24five
  have vd : a 24 4=8 ∨ a 24 4=17 :=
    phase24_fourteen_thirteen_fifth_domain _ _ _ _ zd (Or.inl w24)
      (g24five.1 _ (by simp)) g24five.2 last24five
  have e23three := caps_window_partial_edge width rows hc b hb
    23 (by decide) 3 (by decide) (by omega)
  change partialEdgeB 23 ((Q 23).take 3) ((Q 24).take 3) (c 23 3)=true at e23three
  rw [p23three,p24three] at e23three
  have g23three := partial_bounds _ _ _ _ e23three
  have o23three := stationary_output 23 _ _ _ (by decide) e23three
  have last23three := congrArg (fun P : List Nat => P.getD 2 0) o23three
  change (a 23 2+1)%10+(a 23 2+c 23 3)%10=a 24 2 at last23three
  have step232 := high_carry_step (b+23) (Q 23) 2
    (by have := hlen 23 (by decide); omega)
  change c 23 2=(a 23 2+c 23 3)/10 at step232
  have zero23third : (a 23 2+c 23 3)/10=0 := by omega
  have e23four := caps_window_partial_edge width rows hc b hb
    23 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 23 ((Q 23).take 4) ((Q 24).take 4) (c 23 4)=true at e23four
  rw [p23four,p24four] at e23four
  have g23four := partial_bounds _ _ _ _ e23four
  have o23four := stationary_output 23 _ _ _ (by decide) e23four
  have last23four := congrArg (fun P : List Nat => P.getD 3 0) o23four
  change (a 23 3+(a 23 2+1)/10)%10+
    (a 23 3+c 23 4)%10=a 24 3 at last23four
  rw [w24] at last23four
  have step233 := high_carry_step (b+23) (Q 23) 3
    (by have := hlen 23 (by decide); omega)
  change c 23 3=(a 23 3+c 23 4)/10 at step233
  have e23five := caps_window_partial_edge width rows hc b hb
    23 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 23 ((Q 23).take 5) ((Q 24).take 5) (c 23 5)=true at e23five
  rw [p23five,p24five] at e23five
  have g23five := partial_bounds _ _ _ _ e23five
  have o23five := stationary_output 23 _ _ _ (by decide) e23five
  have last23five := congrArg (fun P : List Nat => P.getD 4 0) o23five
  change (a 23 4+(a 23 3+(a 23 2+1)/10)/10)%10+
    (a 23 4+c 23 5)%10=a 24 4 at last23five
  have step234 := high_carry_step (b+23) (Q 23) 4
    (by have := hlen 23 (by decide); omega)
  change c 23 4=(a 23 4+c 23 5)/10 at step234
  have e22five := caps_window_partial_edge width rows hc b hb
    22 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 22 ((Q 22).take 5) ((Q 23).take 5) (c 22 5)=true at e22five
  rw [p22five,p23five] at e22five
  have g22five := partial_bounds _ _ _ _ e22five
  have o22five := stationary_output 22 _ _ _ (by decide) e22five
  have third22 := congrArg (fun P : List Nat => P.getD 2 0) o22five
  have fourth22 := congrArg (fun P : List Nat => P.getD 3 0) o22five
  have fifth22 := congrArg (fun P : List Nat => P.getD 4 0) o22five
  change (a 22 2+1)%10+
    (11+(a 22 2+(a 22 3+(a 22 4+c 22 5)/10)/10)/10)%10=a 23 2 at third22
  change (a 22 3+(a 22 2+1)/10)%10+
    (a 22 2+(a 22 3+(a 22 4+c 22 5)/10)/10)%10=a 23 3 at fourth22
  change (a 22 4+(a 22 3+(a 22 2+1)/10)/10)%10+
    (a 22 3+(a 22 4+c 22 5)/10)%10=a 23 4 at fifth22
  have z18 : a 24 2=18 := by
    rcases zd with h9 | h18
    · have qcase := phase23_third_nine_inverse (a 23 2) (c 23 3)
        (g23three.1 _ (by simp)) g23three.2 zero23third
        (by simpa only [h9] using last23three)
      have zero4 : (a 23 3+c 23 4)/10=0 := by omega
      have wcase := phase23_small_fourth_five_cases (a 23 2) (a 23 3) (c 23 4)
        qcase.2 (g23four.1 _ (by simp)) g23four.2 zero4 last23four
      rcases wcase with ⟨q4,w2,c1⟩ | ⟨q9,w2,c0⟩
      · have one5 : (a 23 4+c 23 5)/10=1 := by omega
        have large : 14≤a 23 4 := phase23_two_fifth_large _ _ _
          (g23five.1 _ (by simp)) g23five.2 one5 vd
          (by simpa only [q4,w2] using last23five)
        have upper : a 23 4≤10 := phase22_four_two_fifth_upper _ _ _ _ _
          (g22five.1 _ (by simp)) (g22five.1 _ (by simp))
          (g22five.1 _ (by simp)) g22five.2
          (by simpa only [q4] using third22)
          (by simpa only [w2] using fourth22) fifth22
        omega
      · have inner22 : (a 22 4+c 22 5)/10≤1 := by
          have hs : a 22 4≤18 := g22five.1 _ (by simp)
          have hc5 := g22five.2
          omega
        have lower : 6≤a 23 3 := phase22_nine_fourth_lower
          (a 22 2) (a 22 3) ((a 22 4+c 22 5)/10) (a 23 3)
          (g22five.1 _ (by simp)) (g22five.1 _ (by simp)) inner22
          (by simpa only [q9] using third22) fourth22
        omega
    · exact h18
  have q8 := phase23_third_eighteen_inverse (a 23 2) (c 23 3)
    (g23three.1 _ (by simp)) g23three.2 zero23third
    (by simpa only [z18] using last23three)
  have one4 : (a 23 3+c 23 4)/10=1 := by omega
  have w12 := phase23_eight_five_inverse (a 23 3) (c 23 4)
    (g23four.1 _ (by simp)) g23four.2 one4
    (by simpa only [q8.1] using last23four)
  have one5 : (a 23 4+c 23 5)/10=1 := by omega
  have vcase := phase23_twelve_fifth_cases (a 23 4) (c 23 5) (a 24 4)
    (g23five.1 _ (by simp)) g23five.2 one5 vd
    (by simpa only [q8.1,w12.1] using last23five)
  have upper23 : a 23 4≤16 := phase22_eight_twelve_fifth_upper _ _ _ _ _
    (g22five.1 _ (by simp)) (g22five.1 _ (by simp))
    (g22five.1 _ (by simp)) g22five.2
    (by simpa only [q8.1] using third22)
    (by simpa only [w12.1] using fourth22) fifth22
  have final : a 23 4=13 ∧ c 23 5=1 ∧ a 24 4=8 := by
    rcases vcase with good | bad
    · exact good
    · omega
  refine ⟨?_,?_,final.2.1⟩
  · simpa only [z18,w24,final.2.2] using p24five
  · simpa only [q8.1,w12.1,final.1] using p23five

#print axioms caps_phase25_fourteen_thirteen_earlier_history
end W20ScalarT240.Terminal25FourteenThirteenEarlier
