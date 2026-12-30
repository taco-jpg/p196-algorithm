import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal31AThirdRemaining
import P196.W20ScalarT240.Terminal31AThirdBackwardHistory
import P196.W20ScalarT240.Terminal31TenNineThirteenAForwardSixth

/-! Original A3 remaining eighth-column histories. Source only; native verification pending. -/
namespace W20ScalarT240.Terminal31AThirdEighth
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

private theorem phase25_high_to_high_seventh (p d q e r f : Nat)
    (hp : p≤13) (hd : d≤1) (he : e≤1) (hf : f≤1)
    (hq : (p+d)/10=1)
    (e25 : (p+1)%10+(p+d)%10=q)
    (e26 : q%10+(4+(q+e)/10)%10=r)
    (h27 : (r+f)/10=1) : 12≤p := by
  apply Classical.byContradiction
  intro bad
  have small : p≤11 := by omega
  have qsmall : q≤4 := by
    have bits : d=0 ∨ d=1 := by omega
    rcases bits with rfl | rfl <;> omega
  have qmod : q%10=q := Nat.mod_eq_of_lt (by omega)
  have qzero : (q+e)/10=0 := by omega
  rw [qmod,qzero] at e26
  simp at e26
  omega

private theorem phase24_thirteen_high_future (u c p d q e r f : Nat)
    (hu : u≤18) (hc : c≤1) (hd : d≤1) (he : e≤1) (hf : f≤1)
    (h25 : (p+d)/10=1)
    (e24 : (u+1)%10+(13+(u+c)/10)%10=p)
    (e25 : (p+1)%10+(p+d)%10=q)
    (e26 : q%10+(4+(q+e)/10)%10=r)
    (h27 : (r+f)/10=1) :
    (u=8 ∧ p=12) ∨ (u=17 ∧ p=12) ∨ (u=18 ∧ p=13) := by
  have bits : (u+c)/10=0 ∨ (u+c)/10=1 := by omega
  have low : (u+1)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have upper : p≤13 := by
    rcases bits with bit | bit <;> simp [bit] at e24 <;> omega
  have lower := phase25_high_to_high_seventh p d q e r f
    upper hd he hf h25 e25 e26 h27
  have pcases : p=12 ∨ p=13 := by omega
  rcases pcases with hp | hp <;> rcases bits with bit | bit <;>
    simp [bit] at e24 <;> omega

private theorem phase21_cross_eighth_selected (v c w d t e u : Nat)
    (hv : v≤17) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (h21 : (v+c)/10=1) (h22 : (w+d)/10=1) (h23 : (t+e)/10=0)
    (e21 : v%10+(v+c)%10=w)
    (e22 : (w+1)%10+(9+(w+d)/10)%10=t)
    (e23 : t%10+(t+e)%10=u)
    (hu : u=8 ∨ u=17 ∨ u=18) :
    v=16 ∧ c=1 ∧ w=13 ∧ t=4 ∧ e=0 ∧ u=8 := by
  rw [h22] at e22
  simp at e22
  have bits : c=0 ∨ c=1 := by omega
  rcases hu with hu | hu | hu <;> rcases bits with rfl | rfl <;> omega

private theorem phase21_low_eighth_selected (v c w d t e u : Nat)
    (hv : 7≤v) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (h21 : (v+c)/10=0) (h23 : (t+e)/10=0)
    (e21 : (v+1)%10+(v+c)%10=w)
    (e22 : w%10+(0+(w+d)/10)%10=t)
    (e23 : t%10+(t+e)%10=u)
    (hu : u=8 ∨ u=17 ∨ u=18) :
    (t=8 ∧ e=1 ∧ u=17) ∨ (t=9 ∧ e=0 ∧ u=18) := by
  have vs : v=7 ∨ v=8 ∨ v=9 := by omega
  have bits : c=0 ∨ c=1 := by omega
  rcases hu with hu | hu | hu <;> rcases vs with rfl | rfl | rfl <;>
    rcases bits with rfl | rfl <;> omega

private theorem phase23_five_eighth_domain (t c u d p e : Nat)
    (ht : t≤18) (hc : c≤1) (hd : d≤1) (he : e≤1)
    (h23 : (t+c)/10=1)
    (e23 : t%10+(t+c)%10=u)
    (e24 : (u+1)%10+(12+(u+d)/10)%10=p)
    (h25 : (p+e)/10=1) :
    t=13 ∨ t=14 ∨ t=17 ∨ t=18 := by
  have ubound : u≤18 := by
    have left : t%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have right : (t+c)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    omega
  have bits : c=0 ∨ c=1 := by omega
  have quotient : (u+d)/10=0 ∨ (u+d)/10=1 := by omega
  rcases bits with rfl | rfl <;> rcases quotient with bit | bit <;>
    simp [bit] at e24 <;> omega

private theorem caps_A3_sixth_high_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw8 : 8≤width)
    (h24 : (rows.getD (b+24) []).take 7=[14,3,18,1,4,7,13])
    (h25 : (rows.getD (b+25) []).take 6=[8,12,10,5,11,11])
    (high25 : highCarry (b+25) (rows.getD (b+25) []) 6=1)
    (high27 : highCarry (b+27) (rows.getD (b+27) []) 6=1) :
    (((rows.getD (b+24) []).getD 7 0=8 ∧ (rows.getD (b+25) []).getD 6 0=12) ∨
     ((rows.getD (b+24) []).getD 7 0=17 ∧ (rows.getD (b+25) []).getD 6 0=12) ∨
     ((rows.getD (b+24) []).getD 7 0=18 ∧ (rows.getD (b+25) []).getD 6 0=13)) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 24).take 7=[14,3,18,1,4,7,13] at h24
  change (Q 25).take 6=[8,12,10,5,11,11] at h25
  change c 25 6=1 at high25
  change c 27 6=1 at high27
  change (a 24 7=8 ∧ a 25 6=12) ∨ (a 24 7=17 ∧ a 25 6=12) ∨
    (a 24 7=18 ∧ a 25 6=13)
  have hlen (s : Nat) (hs : s≤27) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p24eight : (Q 24).take 8=[14,3,18,1,4,7,13,a 24 7] := by
    rw [take_succ_getD (Q 24) 7
      (by have := hlen 24 (by decide); omega),h24] <;> rfl
  have p25seven : (Q 25).take 7=[8,12,10,5,11,11,a 25 6] := by
    rw [take_succ_getD (Q 25) 6
      (by have := hlen 25 (by decide); omega),h25] <;> rfl
  have e24eight := caps_window_partial_edge width rows hc b hb
    24 (by decide) 8 (by decide) hw8
  change partialEdgeB 24 ((Q 24).take 8) ((Q 25).take 7) (c 24 8)=true at e24eight
  rw [p24eight,p25seven] at e24eight
  have g24eight := partial_bounds _ _ _ _ e24eight
  have out24eight := moving_output 24 _ _ _ (by decide) e24eight
  have eq24eight := congrArg (fun P : List Nat => P.getD 6 0) out24eight
  change (a 24 7+1)%10+(13+(a 24 7+c 24 8)/10)%10=a 25 6 at eq24eight
  have e25six := caps_window_partial_edge width rows hc b hb
    25 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 25 ((Q 25).take 6) ((Q 26).take 6) (c 25 6)=true at e25six
  rw [h25,high25] at e25six
  have out25six := stationary_output 25 _ _ _ (by decide) e25six
  change [17,5,1,12,3,4]=(Q 26).take 6 at out25six
  have p26six : (Q 26).take 6=[17,5,1,12,3,4] := out25six.symm
  have p26seven : (Q 26).take 7=[17,5,1,12,3,4,a 26 6] := by
    rw [take_succ_getD (Q 26) 6
      (by have := hlen 26 (by decide); omega),p26six] <;> rfl
  have e25seven := caps_window_partial_edge width rows hc b hb
    25 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 25 ((Q 25).take 7) ((Q 26).take 7) (c 25 7)=true at e25seven
  rw [p25seven,p26seven] at e25seven
  have g25seven := partial_bounds _ _ _ _ e25seven
  have out25seven := stationary_output 25 _ _ _ (by decide) e25seven
  have eq25seven := congrArg (fun P : List Nat => P.getD 6 0) out25seven
  change (a 25 6+1)%10+(a 25 6+c 25 7)%10=a 26 6 at eq25seven
  have step25six := high_carry_step (b+25) (Q 25) 6
    (by have := hlen 25 (by decide); omega)
  change c 25 6=(a 25 6+c 25 7)/10 at step25six
  have e26seven := caps_window_partial_edge width rows hc b hb
    26 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 26 ((Q 26).take 7) ((Q 27).take 7) (c 26 7)=true at e26seven
  rw [p26seven] at e26seven
  have g26seven := partial_bounds _ _ _ _ e26seven
  have out26seven := stationary_output 26 _ _ _ (by decide) e26seven
  have eq26seven := congrArg (fun P : List Nat => P.getD 6 0) out26seven
  change (a 26 6)%10+(4+(a 26 6+c 26 7)/10)%10=((Q 27).take 7).getD 6 0 at eq26seven
  have target27 : ((Q 27).take 7).getD 6 0=a 27 6 := by
    change ((Q 27).take 7).getD 6 0=(Q 27).getD 6 0
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (by decide : 6<7)]
  rw [target27] at eq26seven
  have e27seven := caps_window_partial_edge width rows hc b hb
    27 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 27 ((Q 27).take 7) ((Q 28).take 7) (c 27 7)=true at e27seven
  have g27seven := partial_bounds _ _ _ _ e27seven
  have step27six := high_carry_step (b+27) (Q 27) 6
    (by have := hlen 27 (by decide); omega)
  change c 27 6=(a 27 6+c 27 7)/10 at step27six
  exact phase24_thirteen_high_future (a 24 7) (c 24 8)
    (a 25 6) (c 25 7) (a 26 6) (c 26 7) (a 27 6) (c 27 7)
    (g24eight.1 _ (by simp)) g24eight.2 g25seven.2 g26seven.2 g27seven.2
    (step25six.symm.trans high25) eq24eight eq25seven eq26seven
    (step27six.symm.trans high27)

theorem caps_phase31_ten_nine_thirteen_A_third_eighth_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,5,11]) :
    let Q (s : Nat) := rows.getD (b+s) []
    let a (s i : Nat) := (Q s).getD i 0
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    9≤width ∧ ((a 23 6=5 ∧ (a 23 7=13 ∨ a 23 7=14 ∨ a 23 7=17 ∨ a 23 7=18)) ∨
     (a 23 6=6 ∧
       ((a 21 7=16 ∧ c 21 8=1 ∧ a 22 7=13 ∧ a 23 7=4 ∧ c 23 8=0 ∧
           a 24 7=8 ∧ a 25 6=12) ∨
        (a 23 7=8 ∧ c 23 8=1 ∧ a 24 7=17 ∧ a 25 6=12) ∨
        (a 23 7=9 ∧ c 23 8=0 ∧ a 24 7=18 ∧ a 25 6=13)))) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change 9≤width ∧ ((a 23 6=5 ∧ (a 23 7=13 ∨ a 23 7=14 ∨ a 23 7=17 ∨ a 23 7=18)) ∨
     (a 23 6=6 ∧
       ((a 21 7=16 ∧ c 21 8=1 ∧ a 22 7=13 ∧ a 23 7=4 ∧ c 23 8=0 ∧
           a 24 7=8 ∧ a 25 6=12) ∨
        (a 23 7=8 ∧ c 23 8=1 ∧ a 24 7=17 ∧ a 25 6=12) ∨
        (a 23 7=9 ∧ c 23 8=0 ∧ a 24 7=18 ∧ a 25 6=13))))
  have history :=
    Terminal31AThirdRemaining.caps_phase31_ten_nine_thirteen_A_third_two_profiles
      width rows hc b hb h31 h27 h25
  have earlier :=
    Terminal31AThirdRemaining.caps_phase31_ten_nine_thirteen_A_third_earlier_history
      width rows hc b hb h31 h27 h25
  have backward :=
    Terminal31AThirdBackwardHistory.caps_phase31_ten_nine_thirteen_A_third_backward_history
      width rows hc b hb h31 h27 h25
  have hw8 : 8≤width := by have := earlier.1; omega
  have hlen (s : Nat) (hs : s≤27) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p23six : (Q 23).take 6=[16,11,8,10,11,13] := history.2.1
  have p24six : (Q 24).take 6=[14,3,18,1,4,7] := history.2.2.1
  have p23seven : (Q 23).take 7=[16,11,8,10,11,13,a 23 6] := by
    rw [take_succ_getD (Q 23) 6 (by have := hlen 23 (by decide); omega),p23six] <;> rfl
  have p23eight : (Q 23).take 8=[16,11,8,10,11,13,a 23 6,a 23 7] := by
    rw [take_succ_getD (Q 23) 7 (by have := hlen 23 (by decide); omega),p23seven] <;> rfl
  have p24seven : (Q 24).take 7=[14,3,18,1,4,7,a 24 6] := by
    rw [take_succ_getD (Q 24) 6 (by have := hlen 24 (by decide); omega),p24six] <;> rfl
  have p24eight : (Q 24).take 8=[14,3,18,1,4,7,a 24 6,a 24 7] := by
    rw [take_succ_getD (Q 24) 7 (by have := hlen 24 (by decide); omega),p24seven] <;> rfl
  have profiles :
      (a 23 6,c 23 7,a 24 6,c 24 6,a 25 5,c 25 6,a 26 5) ∈
        [(5,1,12,1,10,1,2),(6,0,13,1,11,1,4)] := history.2.2.2
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at profiles
  have low23 : (a 23 6+1)/10=0 := by
    rcases profiles with first | second <;> omega
  have low24 : (a 24 6)/10=1 := by
    rcases profiles with first | second <;> omega
  have high25 : c 25 6=1 := by
    rcases profiles with first | second <;> omega
  have e23eight := caps_window_partial_edge width rows hc b hb
    23 (by decide) 8 (by decide) hw8
  change partialEdgeB 23 ((Q 23).take 8) ((Q 24).take 8) (c 23 8)=true at e23eight
  rw [p23eight,p24eight] at e23eight
  have g23eight := partial_bounds _ _ _ _ e23eight
  have out23eight := stationary_output 23 _ _ _ (by decide) e23eight
  have eq23eight := congrArg (fun P : List Nat => P.getD 7 0) out23eight
  change (a 23 7+(a 23 6+1)/10)%10+(a 23 7+c 23 8)%10=a 24 7 at eq23eight
  rw [low23] at eq23eight
  change (a 23 7)%10+(a 23 7+c 23 8)%10=a 24 7 at eq23eight
  have e24eight := caps_window_partial_edge width rows hc b hb
    24 (by decide) 8 (by decide) hw8
  change partialEdgeB 24 ((Q 24).take 8) ((Q 25).take 7) (c 24 8)=true at e24eight
  rw [p24eight] at e24eight
  have g24eight := partial_bounds _ _ _ _ e24eight
  have out24eight := moving_output 24 _ _ _ (by decide) e24eight
  have eq24eight := congrArg (fun P : List Nat => P.getD 6 0) out24eight
  change (a 24 7+(a 24 6)/10)%10+(a 24 6+(a 24 7+c 24 8)/10)%10=
    ((Q 25).take 7).getD 6 0 at eq24eight
  have target25 : ((Q 25).take 7).getD 6 0=a 25 6 := by
    change ((Q 25).take 7).getD 6 0=(Q 25).getD 6 0
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (by decide : 6<7)]
  rw [target25,low24] at eq24eight
  have e25seven := caps_window_partial_edge width rows hc b hb
    25 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 25 ((Q 25).take 7) ((Q 26).take 7) (c 25 7)=true at e25seven
  have g25seven := partial_bounds _ _ _ _ e25seven
  have step25six := high_carry_step (b+25) (Q 25) 6
    (by have := hlen 25 (by decide); omega)
  change c 25 6=(a 25 6+c 25 7)/10 at step25six
  have step23seven := high_carry_step (b+23) (Q 23) 7
    (by have := hlen 23 (by decide); omega)
  change c 23 7=(a 23 7+c 23 8)/10 at step23seven
  refine ⟨earlier.1,?_⟩
  rcases profiles with first | second
  · have hR : a 23 6=5 := by omega
    have hH : c 23 7=1 := by omega
    have hV : a 24 6=12 := by omega
    have eq24 := eq24eight
    rw [hV] at eq24
    exact Or.inl ⟨hR,phase23_five_eighth_domain (a 23 7) (c 23 8) (a 24 7) (c 24 8)
      (a 25 6) (c 25 7) (g23eight.1 _ (by simp)) g23eight.2 g24eight.2 g25seven.2
      (step23seven.symm.trans hH) eq23eight eq24 (step25six.symm.trans high25)⟩
  · have hR : a 23 6=6 := by omega
    have hH : c 23 7=0 := by omega
    have hV : a 24 6=13 := by omega
    have h25sixth : a 25 5=11 := by omega
    have h26sixth : a 26 5=4 := by omega
    have forward :=
      Terminal31TenNineThirteenAForwardSixth.caps_phase31_ten_nine_thirteen_A_forward_sixth
        width rows hc b hb h31 h27
    have high276 : c 27 6=1 := by
      rcases forward.2 with first | second | third
      · rcases first.1 with zero | wrapped
        · have wrong : a 26 5=0 := zero
          omega
        · have wrong : a 26 5=9 := wrapped.2.1
          omega
      · have wrong : a 26 5=2 ∨ a 26 5=11 := second.1
        omega
      · exact third.2.2.1
    have p25five : (Q 25).take 5=[8,12,10,5,11] := h25
    have p25six : (Q 25).take 6=[8,12,10,5,11,11] := by
      rw [take_succ_getD (Q 25) 5
        (by have := hlen 25 (by decide); omega),p25five]
      change [8,12,10,5,11]++[a 25 5]=_
      rw [h25sixth] <;> rfl
    rw [hV] at p24seven
    have future := caps_A3_sixth_high_future width rows hc b hb hw8
      p24seven p25six high25 high276
    change ((a 24 7=8 ∧ a 25 6=12) ∨ (a 24 7=17 ∧ a 25 6=12) ∨
      (a 24 7=18 ∧ a 25 6=13)) at future
    have domains : a 24 7=8 ∨ a 24 7=17 ∨ a 24 7=18 := by
      rcases future with one | two | three <;> omega
    rcases backward with ⟨_,p21six,_,_,p22six,_,_,_,_⟩
    change (Q 21).take 6=[9,5,13,6,8,7] at p21six
    change (Q 22).take 6=[18,11,6,13,16,15] at p22six
    have p21seven : (Q 21).take 7=[9,5,13,6,8,7,a 21 6] := by
      rw [take_succ_getD (Q 21) 6
        (by have := hlen 21 (by decide); omega),p21six] <;> rfl
    have p21eight : (Q 21).take 8=[9,5,13,6,8,7,a 21 6,a 21 7] := by
      rw [take_succ_getD (Q 21) 7
        (by have := hlen 21 (by decide); omega),p21seven] <;> rfl
    have p22seven : (Q 22).take 7=[18,11,6,13,16,15,a 22 6] := by
      rw [take_succ_getD (Q 22) 6
        (by have := hlen 22 (by decide); omega),p22six] <;> rfl
    have p22eight : (Q 22).take 8=[18,11,6,13,16,15,a 22 6,a 22 7] := by
      rw [take_succ_getD (Q 22) 7
        (by have := hlen 22 (by decide); omega),p22seven] <;> rfl
    have e21eight := caps_window_partial_edge width rows hc b hb
      21 (by decide) 8 (by decide) hw8
    change partialEdgeB 21 ((Q 21).take 8) ((Q 22).take 8) (c 21 8)=true at e21eight
    rw [p21eight,p22eight] at e21eight
    have g21eight := partial_bounds _ _ _ _ e21eight
    have out21eight := stationary_output 21 _ _ _ (by decide) e21eight
    have eq21eight := congrArg (fun P : List Nat => P.getD 7 0) out21eight
    change (a 21 7+(a 21 6)/10)%10+(a 21 7+c 21 8)%10=a 22 7 at eq21eight
    have step21seven := high_carry_step (b+21) (Q 21) 7
      (by have := hlen 21 (by decide); omega)
    change c 21 7=(a 21 7+c 21 8)/10 at step21seven
    have e22eight := caps_window_partial_edge width rows hc b hb
      22 (by decide) 8 (by decide) hw8
    change partialEdgeB 22 ((Q 22).take 8) ((Q 23).take 8) (c 22 8)=true at e22eight
    rw [p22eight,p23eight] at e22eight
    have g22eight := partial_bounds _ _ _ _ e22eight
    have out22eight := stationary_output 22 _ _ _ (by decide) e22eight
    have eq22eight := congrArg (fun P : List Nat => P.getD 7 0) out22eight
    change (a 22 7+(a 22 6+1)/10)%10+(a 22 6+(a 22 7+c 22 8)/10)%10=a 23 7 at eq22eight
    have step22seven := high_carry_step (b+22) (Q 22) 7
      (by have := hlen 22 (by decide); omega)
    change c 22 7=(a 22 7+c 22 8)/10 at step22seven
    refine Or.inr ⟨hR,?_⟩
    have prior : ((a 23 6=5 ∧ a 21 6=9 ∧ c 21 7=1 ∧ a 22 6=9 ∧ c 22 7=0 ∧
        (a 20 7=7 ∨ a 20 7=16) ∧ 6≤a 21 7 ∧ a 21 7≤17) ∨
     (a 23 6=6 ∧ a 21 6=9 ∧ c 21 7=1 ∧ a 22 6=9 ∧ c 22 7=1 ∧
        (a 20 7=7 ∨ a 20 7=16) ∧ 6≤a 21 7 ∧ a 21 7≤17) ∨
     (a 23 6=6 ∧ a 21 6=10 ∧ c 21 7=0 ∧ a 22 6=0 ∧
        (a 20 7=8 ∨ a 20 7=17) ∧ 7≤a 21 7 ∧ a 21 7≤18)) := earlier.2
    rcases prior with first | cross | low
    · omega
    · rcases cross with ⟨_,hY,h217,hZ,h227,_,_,hi⟩
      have e21 := eq21eight
      rw [hY] at e21
      change (a 21 7)%10+(a 21 7+c 21 8)%10=a 22 7 at e21
      have e22 := eq22eight
      rw [hZ] at e22
      change (a 22 7+1)%10+(9+(a 22 7+c 22 8)/10)%10=a 23 7 at e22
      have selected := phase21_cross_eighth_selected (a 21 7) (c 21 8)
        (a 22 7) (c 22 8) (a 23 7) (c 23 8) (a 24 7)
        hi g21eight.2 g22eight.2 g23eight.2
        (step21seven.symm.trans h217) (step22seven.symm.trans h227)
        (step23seven.symm.trans hH) e21 e22 eq23eight domains
      rcases selected with ⟨h21,hc21,h22,h23,hc23,h24⟩
      have h25 : a 25 6=12 := by
        rcases future with one | two | three <;> omega
      exact Or.inl ⟨h21,hc21,h22,h23,hc23,h24,h25⟩
    · rcases low with ⟨_,hY,h217,hZ,_,lo,_⟩
      have e21 := eq21eight
      rw [hY] at e21
      change (a 21 7+1)%10+(a 21 7+c 21 8)%10=a 22 7 at e21
      have e22 := eq22eight
      rw [hZ] at e22
      change (a 22 7)%10+(0+(a 22 7+c 22 8)/10)%10=a 23 7 at e22
      have selected := phase21_low_eighth_selected (a 21 7) (c 21 8)
        (a 22 7) (c 22 8) (a 23 7) (c 23 8) (a 24 7)
        lo g21eight.2 g22eight.2 g23eight.2
        (step21seven.symm.trans h217) (step23seven.symm.trans hH)
        e21 e22 eq23eight domains
      rcases selected with ⟨h23,hc23,h24⟩ | ⟨h23,hc23,h24⟩
      · have h25 : a 25 6=12 := by
          rcases future with one | two | three <;> omega
        exact Or.inr (Or.inl ⟨h23,hc23,h24,h25⟩)
      · have h25 : a 25 6=13 := by
          rcases future with one | two | three <;> omega
        exact Or.inr (Or.inr ⟨h23,hc23,h24,h25⟩)

end W20ScalarT240.Terminal31AThirdEighth
