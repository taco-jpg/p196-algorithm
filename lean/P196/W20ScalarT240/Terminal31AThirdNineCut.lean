import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Terminal31AThirdBackwardHistory
import P196.W20ScalarT240.Terminal31TenNineThirteenAThirdSeventhHistory
import P196.W20ScalarT240.Terminal31TenNineThirteenAForwardSixth

/-!
Exclude the retained original A3 seventh9 crossing by continuing its SAME rows.
Actual24 seventh9/H24(7)=0 and actual25 H25(6)=0 force actual25
seventh9/H25(7)=0. The actual25 edge then fixes26 seventh9.
Original A-forward H27(6)=1 requires27 seventh at least9, whereas
the actual26 edge makes it at most4. No stationary-nine theorem is
applied at odd23. The prior crossing was retained until this later conflict.
Width8 comes from the pending public backward-history theorem.
Six complete structural helper blocks and three saved scalar blocks
are unchanged. Complete source only; native verification remains pending.
-/
namespace W20ScalarT240.Terminal31AThirdNineCut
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

private theorem phase24_nine_zero_target_zero (U c W d : Nat)
    (hc : c≤1) (hd : d≤1)
    (hq : (U+c)/10=0) (ht : (W+d)/10=0)
    (he : U%10+(9+(U+c)/10)%10=W) :
    U=0 ∧ W=9 ∧ d=0 := by
  rw [hq] at he
  simp at he
  omega

private theorem phase26_thirteen_nine_next_upper (c Z : Nat)
    (hc : c≤1)
    (he : (9+1)%10+(13+(9+c)/10)%10=Z) :
    Z≤4 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem phase27_one_high_not_small (Z c : Nat)
    (hZ : Z≤4) (hc : c≤1) (hq : (Z+c)/10=1) : False := by
  omega

private theorem caps_A3_wrap_contradiction
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw8 : 8≤width)
    (h24 : (rows.getD (b+24) []).take 7=[14,3,18,1,4,7,9])
    (high24 : highCarry (b+24) (rows.getD (b+24) []) 7=0)
    (h25 : (rows.getD (b+25) []).take 6=[8,12,10,5,11,16])
    (high25 : highCarry (b+25) (rows.getD (b+25) []) 6=0)
    (high27 : highCarry (b+27) (rows.getD (b+27) []) 6=1) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 24).take 7=[14,3,18,1,4,7,9] at h24
  change c 24 7=0 at high24
  change (Q 25).take 6=[8,12,10,5,11,16] at h25
  change c 25 6=0 at high25
  change c 27 6=1 at high27
  have hlen (s : Nat) (hs : s≤27) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p24eight : (Q 24).take 8=[14,3,18,1,4,7,9,a 24 7] := by
    rw [take_succ_getD (Q 24) 7
      (by have := hlen 24 (by decide); omega),h24] <;> rfl
  have p25seven : (Q 25).take 7=[8,12,10,5,11,16,a 25 6] := by
    rw [take_succ_getD (Q 25) 6
      (by have := hlen 25 (by decide); omega),h25] <;> rfl
  have e24eight := caps_window_partial_edge width rows hc b hb
    24 (by decide) 8 (by decide) hw8
  change partialEdgeB 24 ((Q 24).take 8) ((Q 25).take 7) (c 24 8)=true at e24eight
  rw [p24eight,p25seven] at e24eight
  have g24eight := partial_bounds _ _ _ _ e24eight
  have out24eight := moving_output 24 _ _ _ (by decide) e24eight
  have eq24eight := congrArg (fun P : List Nat => P.getD 6 0) out24eight
  change (a 24 7)%10+(9+(a 24 7+c 24 8)/10)%10=a 25 6 at eq24eight
  have e25seven := caps_window_partial_edge width rows hc b hb
    25 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 25 ((Q 25).take 7) ((Q 26).take 7) (c 25 7)=true at e25seven
  have g25seven := partial_bounds _ _ _ _ e25seven
  have step24seven := high_carry_step (b+24) (Q 24) 7
    (by have := hlen 24 (by decide); omega)
  change c 24 7=(a 24 7+c 24 8)/10 at step24seven
  have step25six := high_carry_step (b+25) (Q 25) 6
    (by have := hlen 25 (by decide); omega)
  change c 25 6=(a 25 6+c 25 7)/10 at step25six
  have forced := phase24_nine_zero_target_zero (a 24 7) (c 24 8) (a 25 6) (c 25 7)
    g24eight.2 g25seven.2
    (step24seven.symm.trans high24) (step25six.symm.trans high25) eq24eight
  rw [forced.2.1] at p25seven
  rw [p25seven,forced.2.2] at e25seven
  have out25seven := stationary_output 25 _ _ _ (by decide) e25seven
  change [17,5,1,12,3,13,9]=(Q 26).take 7 at out25seven
  have p26seven : (Q 26).take 7=[17,5,1,12,3,13,9] := out25seven.symm
  have e26seven := caps_window_partial_edge width rows hc b hb
    26 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 26 ((Q 26).take 7) ((Q 27).take 7) (c 26 7)=true at e26seven
  rw [p26seven] at e26seven
  have g26seven := partial_bounds _ _ _ _ e26seven
  have out26seven := stationary_output 26 _ _ _ (by decide) e26seven
  have eq26seven := congrArg (fun P : List Nat => P.getD 6 0) out26seven
  change (9+1)%10+(13+(9+c 26 7)/10)%10=((Q 27).take 7).getD 6 0 at eq26seven
  have target27 : ((Q 27).take 7).getD 6 0=a 27 6 := by
    change ((Q 27).take 7).getD 6 0=(Q 27).getD 6 0
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (by decide : 6<7)]
  rw [target27] at eq26seven
  have small27 := phase26_thirteen_nine_next_upper (c 26 7) (a 27 6)
    g26seven.2 eq26seven
  have e27seven := caps_window_partial_edge width rows hc b hb
    27 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 27 ((Q 27).take 7) ((Q 28).take 7) (c 27 7)=true at e27seven
  have g27seven := partial_bounds _ _ _ _ e27seven
  have step27six := high_carry_step (b+27) (Q 27) 6
    (by have := hlen 27 (by decide); omega)
  change c 27 6=(a 27 6+c 27 7)/10 at step27six
  exact phase27_one_high_not_small (a 27 6) (c 27 7)
    small27 g27seven.2 (step27six.symm.trans high27)


theorem caps_phase31_ten_nine_thirteen_A_third_seventh_ne_nine
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,5,11]) :
    (rows.getD (b+23) []).getD 6 0≠9 := by
  intro nine
  have history :=
    Terminal31TenNineThirteenAThirdSeventhHistory.caps_phase31_ten_nine_thirteen_A_third_seventh_history
      width rows hc b hb h31 h27 h25
  have backward :=
    Terminal31AThirdBackwardHistory.caps_phase31_ten_nine_thirteen_A_third_backward_history
      width rows hc b hb h31 h27 h25
  have hw8 : 8≤width := backward.1
  have selected :
      (rows.getD (b+24) []).getD 6 0=9 ∧
      (rows.getD (b+25) []).getD 5 0=16 ∧
      highCarry (b+25) (rows.getD (b+25) []) 6=0 ∧
      (rows.getD (b+26) []).getD 5 0=13 := by
    have profiles := history.2.2.2.1
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at profiles
    rcases profiles with one | two | three | four | five | six <;> omega
  have high247 : highCarry (b+24) (rows.getD (b+24) []) 7=0 :=
    history.2.2.2.2 selected.1
  have len24 : (rows.getD (b+24) []).length=width :=
    (caps_head_data width rows hc (b+24) (by omega)).source_length
  have len25 : (rows.getD (b+25) []).length=width :=
    (caps_head_data width rows hc (b+25) (by omega)).source_length
  have p24seven : (rows.getD (b+24) []).take 7=[14,3,18,1,4,7,9] := by
    rw [take_succ_getD (rows.getD (b+24) []) 6 (by omega),
      history.2.2.1,selected.1] <;> rfl
  have p25six : (rows.getD (b+25) []).take 6=[8,12,10,5,11,16] := by
    rw [take_succ_getD (rows.getD (b+25) []) 5 (by omega),
      h25,selected.2.1] <;> rfl
  have forward := Terminal31TenNineThirteenAForwardSixth.caps_phase31_ten_nine_thirteen_A_forward_sixth
    width rows hc b hb h31 h27
  have high276 : highCarry (b+27) (rows.getD (b+27) []) 6=1 := by
    rcases forward.2 with first | second | third
    · rcases first.1 with zero | wrapped
      · have wrong : (rows.getD (b+26) []).getD 5 0=0 := zero
        omega
      · have wrong : (rows.getD (b+26) []).getD 5 0=9 := wrapped.2.1
        omega
    · have wrong := second.1
      omega
    · exact third.2.2.1
  exact caps_A3_wrap_contradiction width rows hc b hb hw8
    p24seven high247 p25six selected.2.2.1 high276

end W20ScalarT240.Terminal31AThirdNineCut
