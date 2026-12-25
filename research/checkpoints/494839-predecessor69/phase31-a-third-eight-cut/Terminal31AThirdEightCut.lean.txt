import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.Terminal31AThirdBackwardHistory
import P196.W20ScalarT240.Terminal31TenNineThirteenAThirdSeventhHistory
import P196.W20ScalarT240.Terminal31TenNineThirteenAForwardSixth

/-! Original A3 seventh-eight actual-history cut. Source only; native verification pending. -/
namespace W20ScalarT240.Terminal31AThirdEightCut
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

private theorem phase26_thirteen_nine_next_upper (c Z : Nat)
    (hc : c≤1)
    (he : (9+1)%10+(13+(9+c)/10)%10=Z) :
    Z≤4 := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem phase27_one_high_not_small (Z c : Nat)
    (hZ : Z≤4) (hc : c≤1) (hq : (Z+c)/10=1) : False := by
  omega

private theorem phase20_two_eleven_next_upper (s x c L y : Nat)
    (hs : s=2 ∨ s=11) (hx : x≤18) (hc : c≤1)
    (he : (x+L)%10+(s+(x+c)/10)%10=y) : y≤12 := by
  have low : (x+L)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases hs with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase21_high_seventh_to_eight (y h z c : Nat)
    (hy : y≤12) (hh : h≤1) (hz : z≤18) (hc : c≤1)
    (hq : (y+h)/10=1)
    (he21 : y%10+(y+h)%10=z)
    (he22 : (z+1)%10+(15+(z+c)/10)%10=8) :
    y=11 ∧ h=0 ∧ z=2 := by
  have bits : h=0 ∨ h=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem phase20_actual_eighth (q r s x c : Nat)
    (hq : q=3 ∨ q=12) (hr : r=5 ∨ r=14) (hs : s=2 ∨ s=11)
    (hx : x≤18) (hc : c≤1)
    (he : (x+(s+(r+q/10)/10)/10)%10+(s+(x+c)/10)%10=11) :
    (x=9 ∧ c=0) ∨ x=18 := by
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
    rcases hs with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase20_nine_eighteen_next_lower (x z c L v : Nat)
    (hz : z≤18) (hc : c≤1)
    (hx : (x=9 ∧ (z+c)/10=0) ∨ x=18)
    (he : (z+L)%10+(x+(z+c)/10)%10=v) : 8≤v := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hx with low | high
  · rw [low.1,low.2] at he
    simp at he
    omega
  · rw [high] at he
    rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase21_eight_nine_next_domain (v c w : Nat)
    (hv : 8≤v) (hc : c≤1) (hq : (v+c)/10=0)
    (he : (v+1)%10+(v+c)%10=w) : w=9 ∨ w=17 ∨ w=18 := by
  have vs : v=8 ∨ v=9 := by omega
  have cs : c=0 ∨ c=1 := by omega
  rcases vs with rfl | rfl <;> rcases cs with rfl | rfl <;> omega

private theorem phase22_two_eighth_domain (w c v : Nat)
    (hw : w=9 ∨ w=17 ∨ w=18) (hc : c≤1)
    (he : w%10+(2+(w+c)/10)%10=v) : 10≤v ∧ v≤12 := by
  rcases hw with rfl | rfl | rfl <;> omega

private theorem phase23_ten_twelve_eighth_upper (v c u : Nat)
    (hlo : 10≤v) (hhi : v≤12) (hc : c≤1)
    (he : v%10+(v+c)%10=u) : u≤5 := by
  omega

private theorem phase24_eighteen_small_next_nine (u c w d : Nat)
    (hu : u≤5) (hc : c≤1) (hd : d≤1) (hq : (w+d)/10=0)
    (he : (u+1)%10+(18+(u+c)/10)%10=w) :
    u=0 ∧ w=9 ∧ d=0 := by
  have zero : (u+c)/10=0 := by omega
  simp [zero] at he
  omega

private theorem caps_A3_eight_eighth_interval
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,5,11])
    (eight : (rows.getD (b+23) []).getD 6 0=8) :
    9≤width ∧
    10≤(rows.getD (b+23) []).getD 7 0 ∧
    (rows.getD (b+23) []).getD 7 0≤12 := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change a 23 6=8 at eight
  change 9≤width ∧ 10≤a 23 7 ∧ a 23 7≤12
  have history :=
    Terminal31TenNineThirteenAThirdSeventhHistory.caps_phase31_ten_nine_thirteen_A_third_seventh_history
      width rows hc b hb h31 h27 h25
  have backward :=
    Terminal31AThirdBackwardHistory.caps_phase31_ten_nine_thirteen_A_third_backward_history
      width rows hc b hb h31 h27 h25
  rcases backward with ⟨hw8,p21six,_,high216,p22six,p20four,q20,r20,s20⟩
  change (Q 21).take 6=[9,5,13,6,8,7] at p21six
  change c 21 6=1 at high216
  change (Q 22).take 6=[18,11,6,13,16,15] at p22six
  change (Q 20).take 4=[12,15,9,3] at p20four
  change a 20 4=3 ∨ a 20 4=12 at q20
  change a 20 5=5 ∨ a 20 5=14 at r20
  change a 20 6=2 ∨ a 20 6=11 at s20
  have p23six : (Q 23).take 6=[16,11,8,10,11,13] := history.2.1
  have hlen (s : Nat) (hs : s≤24) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p20five : (Q 20).take 5=[12,15,9,3,a 20 4] := by
    rw [take_succ_getD (Q 20) 4 (by have := hlen 20 (by decide); omega),p20four] <;> rfl
  have p20six : (Q 20).take 6=[12,15,9,3,a 20 4,a 20 5] := by
    rw [take_succ_getD (Q 20) 5 (by have := hlen 20 (by decide); omega),p20five] <;> rfl
  have p20seven : (Q 20).take 7=[12,15,9,3,a 20 4,a 20 5,a 20 6] := by
    rw [take_succ_getD (Q 20) 6 (by have := hlen 20 (by decide); omega),p20six] <;> rfl
  have p20eight : (Q 20).take 8=[12,15,9,3,a 20 4,a 20 5,a 20 6,a 20 7] := by
    rw [take_succ_getD (Q 20) 7 (by have := hlen 20 (by decide); omega),p20seven] <;> rfl
  have p21seven : (Q 21).take 7=[9,5,13,6,8,7,a 21 6] := by
    rw [take_succ_getD (Q 21) 6 (by have := hlen 21 (by decide); omega),p21six] <;> rfl
  have p22seven : (Q 22).take 7=[18,11,6,13,16,15,a 22 6] := by
    rw [take_succ_getD (Q 22) 6 (by have := hlen 22 (by decide); omega),p22six] <;> rfl
  have p23seven : (Q 23).take 7=[16,11,8,10,11,13,8] := by
    rw [take_succ_getD (Q 23) 6 (by have := hlen 23 (by decide); omega),p23six]
    change [16,11,8,10,11,13]++[a 23 6]=_
    rw [eight] <;> rfl
  have e20eight := caps_window_partial_edge width rows hc b hb
    20 (by decide) 8 (by decide) hw8
  change partialEdgeB 20 ((Q 20).take 8) ((Q 21).take 7) (c 20 8)=true at e20eight
  rw [p20eight,p21seven] at e20eight
  have g20eight := partial_bounds _ _ _ _ e20eight
  have out20eight := moving_output 20 _ _ _ (by decide) e20eight
  have eq20eight := congrArg (fun P : List Nat => P.getD 6 0) out20eight
  change (a 20 7+(a 20 6+(a 20 5+(a 20 4)/10)/10)/10)%10+
    (a 20 6+(a 20 7+c 20 8)/10)%10=a 21 6 at eq20eight
  have upper21 := phase20_two_eleven_next_upper (a 20 6) (a 20 7) (c 20 8)
    ((a 20 6+(a 20 5+(a 20 4)/10)/10)/10) (a 21 6)
    s20 (g20eight.1 _ (by simp)) g20eight.2 eq20eight
  have e21seven := caps_window_partial_edge width rows hc b hb
    21 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 21 ((Q 21).take 7) ((Q 22).take 7) (c 21 7)=true at e21seven
  rw [p21seven,p22seven] at e21seven
  have g21seven := partial_bounds _ _ _ _ e21seven
  have out21seven := stationary_output 21 _ _ _ (by decide) e21seven
  have eq21seven := congrArg (fun P : List Nat => P.getD 6 0) out21seven
  change (a 21 6)%10+(a 21 6+c 21 7)%10=a 22 6 at eq21seven
  have step21six := high_carry_step (b+21) (Q 21) 6
    (by have := hlen 21 (by decide); omega)
  change c 21 6=(a 21 6+c 21 7)/10 at step21six
  have e22seven := caps_window_partial_edge width rows hc b hb
    22 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 22 ((Q 22).take 7) ((Q 23).take 7) (c 22 7)=true at e22seven
  rw [p22seven,p23seven] at e22seven
  have g22seven := partial_bounds _ _ _ _ e22seven
  have out22seven := stationary_output 22 _ _ _ (by decide) e22seven
  have eq22seven := congrArg (fun P : List Nat => P.getD 6 0) out22seven
  change (a 22 6+1)%10+(15+(a 22 6+c 22 7)/10)%10=8 at eq22seven
  have selected := phase21_high_seventh_to_eight
    (a 21 6) (c 21 7) (a 22 6) (c 22 7)
    upper21 g21seven.2 (g22seven.1 _ (by simp)) g22seven.2
    (step21six.symm.trans high216) eq21seven eq22seven
  rw [selected.1] at eq20eight p21seven
  rw [selected.2.2] at p22seven
  have eighth20 := phase20_actual_eighth (a 20 4) (a 20 5) (a 20 6) (a 20 7) (c 20 8)
    q20 r20 s20 (g20eight.1 _ (by simp)) g20eight.2 eq20eight
  have hw9 : 9≤width := by
    by_cases enough : 9≤width
    · exact enough
    · have we : width=8 := by omega
      have tail := caps_scalar_tail width rows hc (b+20) (by omega)
      rw [we] at tail
      change a 20 7=scalar (b+20) at tail
      have scalars : scalar (b+20)=14 ∨ scalar (b+20)=2 ∨ scalar (b+20)=8 := by
        rcases hb with rfl | rfl | rfl <;> decide +kernel
      rcases eighth20 with low | high <;> omega
  have p20nine : (Q 20).take 9=[12,15,9,3,a 20 4,a 20 5,a 20 6,a 20 7,a 20 8] := by
    rw [take_succ_getD (Q 20) 8 (by have := hlen 20 (by decide); omega),p20eight] <;> rfl
  have p21eight : (Q 21).take 8=[9,5,13,6,8,7,11,a 21 7] := by
    rw [take_succ_getD (Q 21) 7 (by have := hlen 21 (by decide); omega),p21seven] <;> rfl
  have p22eight : (Q 22).take 8=[18,11,6,13,16,15,2,a 22 7] := by
    rw [take_succ_getD (Q 22) 7 (by have := hlen 22 (by decide); omega),p22seven] <;> rfl
  have p23eight : (Q 23).take 8=[16,11,8,10,11,13,8,a 23 7] := by
    rw [take_succ_getD (Q 23) 7 (by have := hlen 23 (by decide); omega),p23seven] <;> rfl
  have e20nine := caps_window_partial_edge width rows hc b hb
    20 (by decide) 9 (by decide) hw9
  change partialEdgeB 20 ((Q 20).take 9) ((Q 21).take 8) (c 20 9)=true at e20nine
  rw [p20nine,p21eight] at e20nine
  have g20nine := partial_bounds _ _ _ _ e20nine
  have out20nine := moving_output 20 _ _ _ (by decide) e20nine
  have eq20nine := congrArg (fun P : List Nat => P.getD 7 0) out20nine
  change (a 20 8+(a 20 7+(a 20 6+(a 20 5+(a 20 4)/10)/10)/10)/10)%10+
    (a 20 7+(a 20 8+c 20 9)/10)%10=a 21 7 at eq20nine
  have step20eight := high_carry_step (b+20) (Q 20) 8
    (by have := hlen 20 (by decide); omega)
  change c 20 8=(a 20 8+c 20 9)/10 at step20eight
  have coupled20 :
      (a 20 7=9 ∧ (a 20 8+c 20 9)/10=0) ∨ a 20 7=18 := by
    rcases eighth20 with low | high
    · exact Or.inl ⟨low.1,step20eight.symm.trans low.2⟩
    · exact Or.inr high
  have lower21 := phase20_nine_eighteen_next_lower
    (a 20 7) (a 20 8) (c 20 9)
    ((a 20 7+(a 20 6+(a 20 5+(a 20 4)/10)/10)/10)/10) (a 21 7)
    (g20nine.1 _ (by simp)) g20nine.2 coupled20 eq20nine
  have e21eight := caps_window_partial_edge width rows hc b hb
    21 (by decide) 8 (by decide) hw8
  change partialEdgeB 21 ((Q 21).take 8) ((Q 22).take 8) (c 21 8)=true at e21eight
  rw [p21eight,p22eight] at e21eight
  have g21eight := partial_bounds _ _ _ _ e21eight
  have out21eight := stationary_output 21 _ _ _ (by decide) e21eight
  have eq21eight := congrArg (fun P : List Nat => P.getD 7 0) out21eight
  change (a 21 7+1)%10+(a 21 7+c 21 8)%10=a 22 7 at eq21eight
  have step21seven := high_carry_step (b+21) (Q 21) 7
    (by have := hlen 21 (by decide); omega)
  change c 21 7=(a 21 7+c 21 8)/10 at step21seven
  have domain22 := phase21_eight_nine_next_domain (a 21 7) (c 21 8) (a 22 7)
    lower21 g21eight.2 (step21seven.symm.trans selected.2.1) eq21eight
  have e22eight := caps_window_partial_edge width rows hc b hb
    22 (by decide) 8 (by decide) hw8
  change partialEdgeB 22 ((Q 22).take 8) ((Q 23).take 8) (c 22 8)=true at e22eight
  rw [p22eight,p23eight] at e22eight
  have g22eight := partial_bounds _ _ _ _ e22eight
  have out22eight := stationary_output 22 _ _ _ (by decide) e22eight
  have eq22eight := congrArg (fun P : List Nat => P.getD 7 0) out22eight
  change (a 22 7)%10+(2+(a 22 7+c 22 8)/10)%10=a 23 7 at eq22eight
  exact ⟨hw9,phase22_two_eighth_domain (a 22 7) (c 22 8) (a 23 7)
    domain22 g22eight.2 eq22eight⟩

private theorem caps_A3_eighteen_small_contradiction
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw8 : 8≤width)
    (h24 : (rows.getD (b+24) []).take 7=[14,3,18,1,4,7,18])
    (small24 : (rows.getD (b+24) []).getD 7 0≤5)
    (h25 : (rows.getD (b+25) []).take 6=[8,12,10,5,11,16])
    (high25 : highCarry (b+25) (rows.getD (b+25) []) 6=0)
    (high27 : highCarry (b+27) (rows.getD (b+27) []) 6=1) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 24).take 7=[14,3,18,1,4,7,18] at h24
  change a 24 7≤5 at small24
  change (Q 25).take 6=[8,12,10,5,11,16] at h25
  change c 25 6=0 at high25
  change c 27 6=1 at high27
  have hlen (s : Nat) (hs : s≤27) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have p24eight : (Q 24).take 8=[14,3,18,1,4,7,18,a 24 7] := by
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
  change (a 24 7+1)%10+(18+(a 24 7+c 24 8)/10)%10=a 25 6 at eq24eight
  have e25seven := caps_window_partial_edge width rows hc b hb
    25 (by decide) 7 (by decide) (by omega)
  change partialEdgeB 25 ((Q 25).take 7) ((Q 26).take 7) (c 25 7)=true at e25seven
  have g25seven := partial_bounds _ _ _ _ e25seven
  have step25six := high_carry_step (b+25) (Q 25) 6
    (by have := hlen 25 (by decide); omega)
  change c 25 6=(a 25 6+c 25 7)/10 at step25six
  have forced := phase24_eighteen_small_next_nine (a 24 7) (c 24 8) (a 25 6) (c 25 7)
    small24 g24eight.2 g25seven.2
    (step25six.symm.trans high25) eq24eight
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

theorem caps_phase31_ten_nine_thirteen_A_third_seventh_ne_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,5,11]) :
    (rows.getD (b+23) []).getD 6 0≠8 := by
  intro eight
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  have history :=
    Terminal31TenNineThirteenAThirdSeventhHistory.caps_phase31_ten_nine_thirteen_A_third_seventh_history
      width rows hc b hb h31 h27 h25
  have interval := caps_A3_eight_eighth_interval width rows hc b hb h31 h27 h25 eight
  have hw8 : 8≤width := by omega
  have len23 : (Q 23).length=width :=
    (caps_head_data width rows hc (b+23) (by omega)).source_length
  have p23seven : (Q 23).take 7=[16,11,8,10,11,13,8] := by
    rw [take_succ_getD (Q 23) 6 (by omega),history.2.1,eight] <;> rfl
  have p23eight : (Q 23).take 8=[16,11,8,10,11,13,8,a 23 7] := by
    rw [take_succ_getD (Q 23) 7 (by omega),p23seven] <;> rfl
  have e23eight := caps_window_partial_edge width rows hc b hb
    23 (by decide) 8 (by decide) hw8
  change partialEdgeB 23 ((Q 23).take 8) ((Q 24).take 8) (c 23 8)=true at e23eight
  rw [p23eight] at e23eight
  have g23eight := partial_bounds _ _ _ _ e23eight
  have out23eight := stationary_output 23 _ _ _ (by decide) e23eight
  have eq23eight := congrArg (fun P : List Nat => P.getD 7 0) out23eight
  change (a 23 7)%10+(a 23 7+c 23 8)%10=((Q 24).take 8).getD 7 0 at eq23eight
  have target24 : ((Q 24).take 8).getD 7 0=a 24 7 := by
    change ((Q 24).take 8).getD 7 0=(Q 24).getD 7 0
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (by decide : 7<8)]
  rw [target24] at eq23eight
  have small24 : (rows.getD (b+24) []).getD 7 0≤5 :=
    phase23_ten_twelve_eighth_upper (a 23 7) (c 23 8) (a 24 7)
      interval.2.1 interval.2.2 g23eight.2 eq23eight
  have high237 : highCarry (b+23) (rows.getD (b+23) []) 7=1 := by
    have step := high_carry_step (b+23) (Q 23) 7 (by omega)
    change c 23 7=(a 23 7+c 23 8)/10 at step
    have one : (a 23 7+c 23 8)/10=1 := by
      have lo : 10≤a 23 7 := interval.2.1
      have hi : a 23 7≤12 := interval.2.2
      omega
    exact step.trans one
  have selected :
      (rows.getD (b+24) []).getD 6 0=18 ∧
      (rows.getD (b+25) []).getD 5 0=16 ∧
      highCarry (b+25) (rows.getD (b+25) []) 6=0 ∧
      (rows.getD (b+26) []).getD 5 0=13 := by
    have profiles := history.2.2.2.1
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at profiles
    rcases profiles with one | two | three | four | five | six <;> omega
  have len24 : (rows.getD (b+24) []).length=width :=
    (caps_head_data width rows hc (b+24) (by omega)).source_length
  have len25 : (rows.getD (b+25) []).length=width :=
    (caps_head_data width rows hc (b+25) (by omega)).source_length
  have p24seven : (rows.getD (b+24) []).take 7=[14,3,18,1,4,7,18] := by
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
  exact caps_A3_eighteen_small_contradiction width rows hc b hb hw8
    p24seven small24 p25six selected.2.2.1 high276

end W20ScalarT240.Terminal31AThirdEightCut
