import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.Terminal31TenNineThirteenALowSixth
import P196.W20ScalarT240.Terminal31TenNineThirteenAFirstEarlier
import P196.W20ScalarT240.Terminal31TenNineThirteenEarlier

/-!
Original A1 retains only its sixth11 forward history.
The earlier three-profile theorem supplies the SAME original23/24 rows.
Width8 follows internally from their actual scalar tails. The sixth10
alternative contradicts the actual29 high carry through original24–29.
All carries stay at their original row/depth, including the ninth crossing.
No whole-A1 exclusion or native verification is claimed.
-/
namespace W20ScalarT240.Terminal31TenNineThirteenAFirstUniqueHistory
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

private theorem getD_from_take (Q P : List Nat) (n : Nat)
    (h : Q.take n=P) (j : Nat) (hj : j<n) :
    Q.getD j 0=P.getD j 0 := by
  have obs := congrArg (fun R : List Nat => R.getD j 0) h
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj] using obs

private theorem phase23_zero_high_positive (x c U : Nat)
    (hx : x≤18) (hc : c≤1) (hz : (x+c)/10=0)
    (he : (x+1)%10+(x+c)%10=U) : 1≤U := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem phase24_nine_low_next_zero (u c W : Nat)
    (hc : c≤1) (hz : (u+c)/10=0) (hW : W≤9)
    (he : u%10+(9+(u+c)/10)%10=W) : u=0 := by
  have small : u<10 := by omega
  rw [Nat.mod_eq_of_lt small,hz] at he
  change u+9=W at he
  omega

private theorem phase24_eighteen_next_lower (u c W : Nat)
    (hu : u≤18) (hc : c≤1)
    (he : (u+1)%10+(18+(u+c)/10)%10=W) : 8≤W := by
  have bits : (u+c)/10=0 ∨ (u+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase25_small_seven_domain (W c V : Nat)
    (hW : W=8 ∨ W=9) (hc : c≤1) (hz : (W+c)/10=0)
    (he : (W+1)%10+(W+c)%10=V) : V=9 ∨ V=17 ∨ V=18 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hW with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase26_zero_next_small (V c Z : Nat)
    (hV : V=9 ∨ V=17 ∨ V=18) (hc : c≤1) (hZ : Z≤9)
    (he : V%10+(0+(V+c)/10)%10=Z) : Z=8 ∨ Z=9 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hV with rfl | rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase27_small_seven_domain (Z c G : Nat)
    (hZ : Z=8 ∨ Z=9) (hc : c≤1) (hz : (Z+c)/10=0)
    (he : Z%10+(Z+c)%10=G) : G=16 ∨ G=17 ∨ G=18 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hZ with rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem phase28_six_next_large (G c Y : Nat)
    (hG : G=16 ∨ G=17 ∨ G=18) (hc : c≤1)
    (he : G%10+(6+(G+c)/10)%10=Y) : 13≤Y := by
  have bits : c=0 ∨ c=1 := by omega
  rcases hG with rfl | rfl | rfl <;> rcases bits with rfl | rfl <;> omega

private theorem caps_A_first_nine_zero_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 8≤width)
    (p23 : (rows.getD (b+23) []).take 7=[16,11,8,10,9,10,9])
    (p24 : (rows.getD (b+24) []).take 7=[14,3,18,1,0,1,9])
    (h237 : highCarry (b+23) (rows.getD (b+23) []) 7=0)
    (h247 : highCarry (b+24) (rows.getD (b+24) []) 7=0)
    (h256 : highCarry (b+25) (rows.getD (b+25) []) 6=0) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 23).take 7=[16,11,8,10,9,10,9] at p23
  change (Q 24).take 7=[14,3,18,1,0,1,9] at p24
  change c 23 7=0 at h237
  change c 24 7=0 at h247
  change c 25 6=0 at h256
  have hlen (s : Nat) (hs : s≤25) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p23eight : (Q 23).take 8=[16,11,8,10,9,10,9,a 23 7] := by
    rw [take_succ_getD (Q 23) 7 (by have := hlen 23 (by decide); omega),p23] <;> rfl
  have p24eight : (Q 24).take 8=[14,3,18,1,0,1,9,a 24 7] := by
    rw [take_succ_getD (Q 24) 7 (by have := hlen 24 (by decide); omega),p24] <;> rfl
  have e23 := caps_window_partial_edge width rows hc b hb
    23 (by decide) 8 (by decide) hw
  change partialEdgeB 23 ((Q 23).take 8) ((Q 24).take 8) (c 23 8)=true at e23
  rw [p23eight,p24eight] at e23
  have g23 := partial_bounds _ _ _ _ e23
  have out23 := stationary_output 23 _ _ _ (by decide) e23
  have eq23 := congrArg (fun P : List Nat => P.getD 7 0) out23
  change (a 23 7+1)%10+(a 23 7+c 23 8)%10=a 24 7 at eq23
  have step23 := high_carry_step (b+23) (Q 23) 7
    (by have := hlen 23 (by decide); omega)
  change c 23 7=(a 23 7+c 23 8)/10 at step23
  have positive := phase23_zero_high_positive (a 23 7) (c 23 8) (a 24 7)
    (g23.1 _ (by simp)) g23.2 (step23.symm.trans h237) eq23
  have e24 := caps_window_partial_edge width rows hc b hb
    24 (by decide) 8 (by decide) hw
  change partialEdgeB 24 ((Q 24).take 8) ((Q 25).take 7) (c 24 8)=true at e24
  rw [p24eight] at e24
  have g24 := partial_bounds _ _ _ _ e24
  have out24 := moving_output 24 _ _ _ (by decide) e24
  have eq24 := congrArg (fun P : List Nat => P.getD 6 0) out24
  change (a 24 7)%10+(9+(a 24 7+c 24 8)/10)%10=((Q 25).take 7).getD 6 0 at eq24
  have target25 : ((Q 25).take 7).getD 6 0=a 25 6 := by
    change ((Q 25).take 7).getD 6 0=(Q 25).getD 6 0
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (by decide : 6<7)]
  rw [target25] at eq24
  have step24 := high_carry_step (b+24) (Q 24) 7
    (by have := hlen 24 (by decide); omega)
  change c 24 7=(a 24 7+c 24 8)/10 at step24
  have step25 := high_carry_step (b+25) (Q 25) 6
    (by have := hlen 25 (by decide); omega)
  change c 25 6=(a 25 6+c 25 7)/10 at step25
  have upper25 : a 25 6≤9 := by omega
  have zero := phase24_nine_low_next_zero (a 24 7) (c 24 8) (a 25 6)
    g24.2 (step24.symm.trans h247) upper25 eq24
  omega

private theorem caps_A_first_eighteen_impossible
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw : 8≤width)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,1,1])
    (S : Nat) (hS : S=1 ∨ S=10)
    (p24 : (rows.getD (b+24) []).take 7=[14,3,18,1,0,S,18])
    (six25 : (rows.getD (b+25) []).getD 5 0=10)
    (high25 : highCarry (b+25) (rows.getD (b+25) []) 6=0)
    (six27 : (rows.getD (b+27) []).getD 5 0=3)
    (high27 : highCarry (b+27) (rows.getD (b+27) []) 6=0) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 27).take 5=[14,13,6,4,6] at h27
  change (Q 25).take 5=[8,12,10,1,1] at h25
  change (Q 24).take 7=[14,3,18,1,0,S,18] at p24
  change a 25 5=10 at six25
  change c 25 6=0 at high25
  change a 27 5=3 at six27
  change c 27 6=0 at high27
  have hlen (s : Nat) (hs : s≤31) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p24eight : (Q 24).take 8=[14,3,18,1,0,S,18,a 24 7] := by
    rw [take_succ_getD (Q 24) 7 (by have := hlen 24 (by decide); omega),p24] <;> rfl
  have p25six : (Q 25).take 6=[8,12,10,1,1,10] := by
    rw [take_succ_getD (Q 25) 5 (by have := hlen 25 (by decide); omega),h25]
    change [8,12,10,1,1]++[a 25 5]=_
    rw [six25] <;> rfl
  have p25seven : (Q 25).take 7=[8,12,10,1,1,10,a 25 6] := by
    rw [take_succ_getD (Q 25) 6 (by have := hlen 25 (by decide); omega),p25six] <;> rfl
  have e24eight := caps_window_partial_edge width rows hc b hb
    24 (by decide) 8 (by decide) hw
  change partialEdgeB 24 ((Q 24).take 8) ((Q 25).take 7) (c 24 8)=true at e24eight
  rw [p24eight,p25seven] at e24eight
  have g24eight := partial_bounds _ _ _ _ e24eight
  have out24eight := moving_output 24 _ _ _ (by decide) e24eight
  have eq24eight := congrArg (fun P : List Nat => P.getD 6 0) out24eight
  change (a 24 7+(18+S/10)/10)%10+
    (18+(a 24 7+c 24 8)/10)%10=a 25 6 at eq24eight
  have low24 : (18+S/10)/10=1 := by
    rcases hS with rfl | rfl <;> decide
  rw [low24] at eq24eight
  have lower25 := phase24_eighteen_next_lower (a 24 7) (c 24 8) (a 25 6)
    (g24eight.1 _ (by simp)) g24eight.2 eq24eight
  have step25six := high_carry_step (b+25) (Q 25) 6
    (by have := hlen 25 (by decide); omega)
  change c 25 6=(a 25 6+c 25 7)/10 at step25six
  have zero25 : (a 25 6+c 25 7)/10=0 := step25six.symm.trans high25
  have domain25 : a 25 6=8 ∨ a 25 6=9 := by omega
  have e25six := caps_window_partial_edge width rows hc b hb
    25 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 25 ((Q 25).take 6) ((Q 26).take 6) (c 25 6)=true at e25six
  rw [p25six,high25] at e25six
  have out25six := stationary_output 25 _ _ _ (by decide) e25six
  change [17,5,1,3,3,0]=(Q 26).take 6 at out25six
  have p26six : (Q 26).take 6=[17,5,1,3,3,0] := out25six.symm
  have p26seven : (Q 26).take 7=[17,5,1,3,3,0,a 26 6] := by
    rw [take_succ_getD (Q 26) 6 (by have := hlen 26 (by decide); omega),p26six] <;> rfl
  have e25seven := caps_window_partial_edge width rows hc b hb
    25 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 25 ((Q 25).take 7) ((Q 26).take 7) (c 25 7)=true at e25seven
  rw [p25seven,p26seven] at e25seven
  have g25seven := partial_bounds _ _ _ _ e25seven
  have out25seven := stationary_output 25 _ _ _ (by decide) e25seven
  have eq25seven := congrArg (fun P : List Nat => P.getD 6 0) out25seven
  change (a 25 6+1)%10+(a 25 6+c 25 7)%10=a 26 6 at eq25seven
  have domain26 := phase25_small_seven_domain (a 25 6) (c 25 7) (a 26 6)
    domain25 g25seven.2 zero25 eq25seven
  have p27six : (Q 27).take 6=[14,13,6,4,6,3] := by
    rw [take_succ_getD (Q 27) 5 (by have := hlen 27 (by decide); omega),h27]
    change [14,13,6,4,6]++[a 27 5]=_
    rw [six27] <;> rfl
  have p27seven : (Q 27).take 7=[14,13,6,4,6,3,a 27 6] := by
    rw [take_succ_getD (Q 27) 6 (by have := hlen 27 (by decide); omega),p27six] <;> rfl
  have step27six := high_carry_step (b+27) (Q 27) 6
    (by have := hlen 27 (by decide); omega)
  change c 27 6=(a 27 6+c 27 7)/10 at step27six
  have zero27 : (a 27 6+c 27 7)/10=0 := step27six.symm.trans high27
  have upper27 : a 27 6≤9 := by omega
  have e26seven := caps_window_partial_edge width rows hc b hb
    26 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 26 ((Q 26).take 7) ((Q 27).take 7) (c 26 7)=true at e26seven
  rw [p26seven,p27seven] at e26seven
  have g26seven := partial_bounds _ _ _ _ e26seven
  have out26seven := stationary_output 26 _ _ _ (by decide) e26seven
  have eq26seven := congrArg (fun P : List Nat => P.getD 6 0) out26seven
  change (a 26 6)%10+(0+(a 26 6+c 26 7)/10)%10=a 27 6 at eq26seven
  have domain27 := phase26_zero_next_small (a 26 6) (c 26 7) (a 27 6)
    domain26 g26seven.2 upper27 eq26seven
  have e27six := caps_window_partial_edge width rows hc b hb
    27 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 27 ((Q 27).take 6) ((Q 28).take 6) (c 27 6)=true at e27six
  rw [p27six,high27] at e27six
  have out27six := stationary_output 27 _ _ _ (by decide) e27six
  change [9,7,13,8,12,6]=(Q 28).take 6 at out27six
  have p28six : (Q 28).take 6=[9,7,13,8,12,6] := out27six.symm
  have p28seven : (Q 28).take 7=[9,7,13,8,12,6,a 28 6] := by
    rw [take_succ_getD (Q 28) 6 (by have := hlen 28 (by decide); omega),p28six] <;> rfl
  have e27seven := caps_window_partial_edge width rows hc b hb
    27 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 27 ((Q 27).take 7) ((Q 28).take 7) (c 27 7)=true at e27seven
  rw [p27seven,p28seven] at e27seven
  have g27seven := partial_bounds _ _ _ _ e27seven
  have out27seven := stationary_output 27 _ _ _ (by decide) e27seven
  have eq27seven := congrArg (fun P : List Nat => P.getD 6 0) out27seven
  change (a 27 6)%10+(a 27 6+c 27 7)%10=a 28 6 at eq27seven
  have domain28 := phase27_small_seven_domain (a 27 6) (c 27 7) (a 28 6)
    domain27 g27seven.2 zero27 eq27seven
  have e28seven := caps_window_partial_edge width rows hc b hb
    28 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 28 ((Q 28).take 7) ((Q 29).take 6) (c 28 7)=true at e28seven
  rw [p28seven] at e28seven
  have g28seven := partial_bounds _ _ _ _ e28seven
  have out28seven := moving_output 28 _ _ _ (by decide) e28seven
  have eq28seven := congrArg (fun P : List Nat => P.getD 5 0) out28seven
  change (a 28 6)%10+(6+(a 28 6+c 28 7)/10)%10=((Q 29).take 6).getD 5 0 at eq28seven
  have target29 : ((Q 29).take 6).getD 5 0=a 29 5 := by
    change ((Q 29).take 6).getD 5 0=(Q 29).getD 5 0
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (by decide : 5<6)]
  rw [target29] at eq28seven
  have lower29 := phase28_six_next_large (a 28 6) (c 28 7) (a 29 5)
    domain28 g28seven.2 eq28seven
  have earlier := Terminal31TenNineThirteenEarlier.caps_phase31_ten_nine_thirteen_earlier_history
    width rows hc b hb h31
  have high29 : c 29 5=0 := earlier.2.2.2.2
  have step29 := high_carry_step (b+29) (Q 29) 5
    (by have := hlen 29 (by decide); omega)
  change c 29 5=(a 29 5+c 29 6)/10 at step29
  omega

theorem caps_phase31_ten_nine_thirteen_A_first_unique_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,1,1]) :
    8≤width ∧
    highCarry (b+23) (rows.getD (b+23) []) 5=1 ∧
    (rows.getD (b+23) []).take 7=[16,11,8,10,9,10,9] ∧
    highCarry (b+23) (rows.getD (b+23) []) 6=0 ∧
    highCarry (b+23) (rows.getD (b+23) []) 7=0 ∧
    (rows.getD (b+24) []).take 7=[14,3,18,1,0,1,9] ∧
    highCarry (b+24) (rows.getD (b+24) []) 7=1 ∧
    highCarry (b+25) (rows.getD (b+25) []) 6=0 ∧
    highCarry (b+26) (rows.getD (b+26) []) 5=0 ∧
    (rows.getD (b+25) []).getD 5 0=11 ∧
    (rows.getD (b+26) []).getD 5 0=2 ∧
    (rows.getD (b+27) []).getD 5 0=5 ∧
    highCarry (b+27) (rows.getD (b+27) []) 6=0 ∧
    (rows.getD (b+28) []).getD 5 0=10 ∧
    (rows.getD (b+29) []).getD 4 0=4 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  have earlier :=
    Terminal31TenNineThirteenAFirstEarlier.caps_phase31_ten_nine_thirteen_A_first_earlier_history
      width rows hc b hb h31 h27 h25
  have forward :=
    Terminal31TenNineThirteenALowSixth.caps_phase31_ten_nine_thirteen_A_first_sixth
      width rows hc b hb h31 h27 h25
  have hw7 : 7≤width := earlier.1
  have high235 : c 23 5=1 := earlier.2.1
  have seventh23 : a 23 6=9 ∨ a 23 6=8 ∨ a 23 6=18 := by
    rcases earlier.2.2 with first | second | third
    · exact Or.inl (getD_from_take (Q 23) _ 7 first.1 6 (by decide))
    · exact Or.inr (Or.inl (getD_from_take (Q 23) _ 7 second.1 6 (by decide)))
    · exact Or.inr (Or.inr (getD_from_take (Q 23) _ 7 third.1 6 (by decide)))
  have hw8 : 8≤width := by
    by_cases enough : 8≤width
    · exact enough
    · have we : width=7 := by omega
      have tail := caps_scalar_tail width rows hc (b+23) (by omega)
      rw [we] at tail
      change a 23 6=scalar (b+23) at tail
      have scalars : scalar (b+23)=4 ∨ scalar (b+23)=16 ∨ scalar (b+23)=10 := by
        rcases hb with rfl | rfl | rfl <;> decide +kernel
      omega
  have high256 : c 25 6=0 := forward.2.1
  have ten_impossible : a 25 5=10 → False := by
    intro ten
    have paired27 : a 27 5=3 ∧ c 27 6=0 := by
      rcases forward.2.2.2 with low | high
      · exact ⟨low.2.2.1,low.2.2.2.1⟩
      · have wrong := high.1
        omega
    rcases earlier.2.2 with first | second | third
    · have high247 : c 24 7=0 := by
        rcases first.2.2.2.2 with low | high
        · exact low.2
        · have wrong := high.1
          omega
      exact caps_A_first_nine_zero_impossible width rows hc b hb hw8
        first.1 first.2.2.2.1 first.2.2.1 high247 high256
    · exact caps_A_first_eighteen_impossible width rows hc b hb hw8
        h31 h27 h25 1 (Or.inl rfl) second.2.2.2.1
        ten high256 paired27.1 paired27.2
    · exact caps_A_first_eighteen_impossible width rows hc b hb hw8
        h31 h27 h25 10 (Or.inr rfl) third.2.2.2.1
        ten high256 paired27.1 paired27.2
  have selectedForward : a 25 5=11 ∧ a 26 5=2 ∧
      a 27 5=5 ∧ c 27 6=0 ∧ a 28 5=10 ∧ a 29 4=4 := by
    rcases forward.2.2.2 with low | high
    · exact False.elim (ten_impossible low.1)
    · exact high
  rcases earlier.2.2 with first | second | third
  · have high247 : c 24 7=1 := by
      rcases first.2.2.2.2 with low | high
      · exact False.elim (ten_impossible low.1)
      · exact high.2
    exact ⟨hw8,high235,first.1,first.2.1,first.2.2.1,
      first.2.2.2.1,high247,high256,forward.2.2.1,selectedForward⟩
  · exact False.elim (ten_impossible second.2.2.2.2)
  · exact False.elim (ten_impossible third.2.2.2.2)

end W20ScalarT240.Terminal31TenNineThirteenAFirstUniqueHistory
