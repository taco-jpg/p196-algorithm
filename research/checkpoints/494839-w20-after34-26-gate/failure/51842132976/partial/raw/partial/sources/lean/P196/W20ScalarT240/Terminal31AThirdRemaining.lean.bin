import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.Terminal31AThirdBackwardHistory
import P196.W20ScalarT240.Terminal31TenNineThirteenAThirdSeventhHistory
import P196.W20ScalarT240.Terminal31AThirdFiveZeroCut
import P196.W20ScalarT240.Terminal31AThirdNineCut
import P196.W20ScalarT240.Terminal31AThirdEightCut

/-! Original A3 residual histories. Source only; native verification pending. -/
namespace W20ScalarT240.Terminal31AThirdRemaining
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

private theorem phase20_two_eleven_next_upper (s x c L y : Nat)
    (hs : s=2 ∨ s=11) (hx : x≤18) (hc : c≤1)
    (he : (x+L)%10+(s+(x+c)/10)%10=y) : y≤12 := by
  have low : (x+L)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases hs with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase21_high_to_five (y h z c : Nat)
    (hy : y≤12) (hh : h≤1) (hz : z≤18) (hc : c≤1)
    (hq : (y+h)/10=1)
    (he21 : y%10+(y+h)%10=z)
    (he22 : (z+1)%10+(15+(z+c)/10)%10=5) :
    y=9 ∧ h=1 ∧ z=9 ∧ c=0 := by
  have bits : h=0 ∨ h=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem phase21_high_to_six (y h z c : Nat)
    (hy : y≤12) (hh : h≤1) (hz : z≤18) (hc : c≤1)
    (hq : (y+h)/10=1)
    (he21 : y%10+(y+h)%10=z)
    (he22 : (z+1)%10+(15+(z+c)/10)%10=6) :
    (y=9 ∧ h=1 ∧ z=9 ∧ c=1) ∨ (y=10 ∧ h=0 ∧ z=0) := by
  have bits : h=0 ∨ h=1 := by omega
  rcases bits with rfl | rfl <;> omega

private theorem phase20_to_nine_eighth (q r s x c : Nat)
    (hq : q=3 ∨ q=12) (hr : r=5 ∨ r=14) (hs : s=2 ∨ s=11)
    (hx : x≤18) (hc : c≤1)
    (he : (x+(s+(r+q/10)/10)/10)%10+(s+(x+c)/10)%10=9) :
    x=7 ∨ x=16 := by
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
    rcases hs with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase20_to_ten_eighth (q r s x c : Nat)
    (hq : q=3 ∨ q=12) (hr : r=5 ∨ r=14) (hs : s=2 ∨ s=11)
    (hx : x≤18) (hc : c≤1)
    (he : (x+(s+(r+q/10)/10)/10)%10+(s+(x+c)/10)%10=10) :
    x=8 ∨ x=17 := by
  have bits : (x+c)/10=0 ∨ (x+c)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
    rcases hs with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase20_seven_sixteen_next_bounds (x z c L v : Nat)
    (hx : x=7 ∨ x=16) (hz : z≤18) (hc : c≤1)
    (he : (z+L)%10+(x+(z+c)/10)%10=v) : 6≤v ∧ v≤17 := by
  have low : (z+L)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hx with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase20_eight_seventeen_next_bounds (x z c L v : Nat)
    (hx : x=8 ∨ x=17) (hz : z≤18) (hc : c≤1)
    (he : (z+L)%10+(x+(z+c)/10)%10=v) : 7≤v ∧ v≤18 := by
  have low : (z+L)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hx with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

theorem caps_phase31_ten_nine_thirteen_A_third_two_profiles
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,5,11]) :
    8≤width ∧
    (rows.getD (b+23) []).take 6=[16,11,8,10,11,13] ∧
    (rows.getD (b+24) []).take 6=[14,3,18,1,4,7] ∧
    (((rows.getD (b+23) []).getD 6 0,
      highCarry (b+23) (rows.getD (b+23) []) 7,
      (rows.getD (b+24) []).getD 6 0,
      highCarry (b+24) (rows.getD (b+24) []) 6,
      (rows.getD (b+25) []).getD 5 0,
      highCarry (b+25) (rows.getD (b+25) []) 6,
      (rows.getD (b+26) []).getD 5 0) ∈
      [(5,1,12,1,10,1,2),(6,0,13,1,11,1,4)]) := by
  have history :=
    Terminal31TenNineThirteenAThirdSeventhHistory.caps_phase31_ten_nine_thirteen_A_third_seventh_history
      width rows hc b hb h31 h27 h25
  have backward :=
    Terminal31AThirdBackwardHistory.caps_phase31_ten_nine_thirteen_A_third_backward_history
      width rows hc b hb h31 h27 h25
  have highFive :=
    Terminal31AThirdFiveZeroCut.caps_phase31_ten_nine_thirteen_A_third_five_requires_high_one
      width rows hc b hb h31 h27 h25
  have noEight :=
    Terminal31AThirdEightCut.caps_phase31_ten_nine_thirteen_A_third_seventh_ne_eight
      width rows hc b hb h31 h27 h25
  have noNine :=
    Terminal31AThirdNineCut.caps_phase31_ten_nine_thirteen_A_third_seventh_ne_nine
      width rows hc b hb h31 h27 h25
  refine ⟨backward.1,history.2.1,history.2.2.1,?_⟩
  have profiles := history.2.2.2.1
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at profiles ⊢
  rcases profiles with one | two | three | four | five | six
  · have h5 : (rows.getD (b+23) []).getD 6 0=5 := by omega
    have hOne := highFive h5
    omega
  · exact Or.inl two
  · exact Or.inr three
  · omega
  · omega
  · omega

theorem caps_phase31_ten_nine_thirteen_A_third_earlier_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,5,11]) :
    let Q (s : Nat) := rows.getD (b+s) []
    let a (s i : Nat) := (Q s).getD i 0
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    9≤width ∧
    ((a 23 6=5 ∧ a 21 6=9 ∧ c 21 7=1 ∧ a 22 6=9 ∧ c 22 7=0 ∧
        (a 20 7=7 ∨ a 20 7=16) ∧ 6≤a 21 7 ∧ a 21 7≤17) ∨
     (a 23 6=6 ∧ a 21 6=9 ∧ c 21 7=1 ∧ a 22 6=9 ∧ c 22 7=1 ∧
        (a 20 7=7 ∨ a 20 7=16) ∧ 6≤a 21 7 ∧ a 21 7≤17) ∨
     (a 23 6=6 ∧ a 21 6=10 ∧ c 21 7=0 ∧ a 22 6=0 ∧
        (a 20 7=8 ∨ a 20 7=17) ∧ 7≤a 21 7 ∧ a 21 7≤18)) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change 9≤width ∧ ((a 23 6=5 ∧ a 21 6=9 ∧ c 21 7=1 ∧ a 22 6=9 ∧ c 22 7=0 ∧
        (a 20 7=7 ∨ a 20 7=16) ∧ 6≤a 21 7 ∧ a 21 7≤17) ∨
     (a 23 6=6 ∧ a 21 6=9 ∧ c 21 7=1 ∧ a 22 6=9 ∧ c 22 7=1 ∧
        (a 20 7=7 ∨ a 20 7=16) ∧ 6≤a 21 7 ∧ a 21 7≤17) ∨
     (a 23 6=6 ∧ a 21 6=10 ∧ c 21 7=0 ∧ a 22 6=0 ∧
        (a 20 7=8 ∨ a 20 7=17) ∧ 7≤a 21 7 ∧ a 21 7≤18))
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
  have p23seven : (Q 23).take 7=[16,11,8,10,11,13,a 23 6] := by
    rw [take_succ_getD (Q 23) 6 (by have := hlen 23 (by decide); omega),p23six] <;> rfl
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
  change (a 22 6+1)%10+(15+(a 22 6+c 22 7)/10)%10=a 23 6 at eq22seven
  have two := caps_phase31_ten_nine_thirteen_A_third_two_profiles
    width rows hc b hb h31 h27 h25
  have r23 : a 23 6=5 ∨ a 23 6=6 := by
    have profiles := two.2.2.2
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at profiles
    rcases profiles with first | second <;> omega
  have earlier :
      ((a 23 6=5 ∧ a 21 6=9 ∧ c 21 7=1 ∧ a 22 6=9 ∧ c 22 7=0 ∧
          (a 20 7=7 ∨ a 20 7=16)) ∨
       (a 23 6=6 ∧ a 21 6=9 ∧ c 21 7=1 ∧ a 22 6=9 ∧ c 22 7=1 ∧
          (a 20 7=7 ∨ a 20 7=16)) ∨
       (a 23 6=6 ∧ a 21 6=10 ∧ c 21 7=0 ∧ a 22 6=0 ∧
          (a 20 7=8 ∨ a 20 7=17))) := by
    rcases r23 with five | six
    · have e22 := eq22seven
      rw [five] at e22
      have selected := phase21_high_to_five (a 21 6) (c 21 7) (a 22 6) (c 22 7)
        upper21 g21seven.2 (g22seven.1 _ (by simp)) g22seven.2
        (step21six.symm.trans high216) eq21seven e22
      have eighth := phase20_to_nine_eighth (a 20 4) (a 20 5) (a 20 6) (a 20 7) (c 20 8)
        q20 r20 s20 (g20eight.1 _ (by simp)) g20eight.2
        (by simpa only [selected.1] using eq20eight)
      exact Or.inl ⟨five,selected.1,selected.2.1,selected.2.2.1,selected.2.2.2,eighth⟩
    · have e22 := eq22seven
      rw [six] at e22
      have selected := phase21_high_to_six (a 21 6) (c 21 7) (a 22 6) (c 22 7)
        upper21 g21seven.2 (g22seven.1 _ (by simp)) g22seven.2
        (step21six.symm.trans high216) eq21seven e22
      rcases selected with ⟨hY,hH,hZ,hC⟩ | ⟨hY,hH,hZ⟩
      · have eighth := phase20_to_nine_eighth (a 20 4) (a 20 5) (a 20 6) (a 20 7) (c 20 8)
          q20 r20 s20 (g20eight.1 _ (by simp)) g20eight.2
          (by simpa only [hY] using eq20eight)
        exact Or.inr (Or.inl ⟨six,hY,hH,hZ,hC,eighth⟩)
      · have eighth := phase20_to_ten_eighth (a 20 4) (a 20 5) (a 20 6) (a 20 7) (c 20 8)
          q20 r20 s20 (g20eight.1 _ (by simp)) g20eight.2
          (by simpa only [hY] using eq20eight)
        exact Or.inr (Or.inr ⟨six,hY,hH,hZ,eighth⟩)
  have hw9 : 9≤width := by
    by_cases enough : 9≤width
    · exact enough
    · have we : width=8 := by omega
      have tail20 := caps_scalar_tail width rows hc (b+20) (by omega)
      rw [we] at tail20
      change a 20 7=scalar (b+20) at tail20
      have scalars : scalar (b+20)=14 ∨ scalar (b+20)=2 ∨ scalar (b+20)=8 := by
        rcases hb with rfl | rfl | rfl <;> decide +kernel
      have eighth20 : a 20 7=8 := by
        rcases earlier with first | second | third <;> omega
      have zero21 : c 21 7=0 := by
        rcases earlier with first | second | third <;> omega
      have force : scalar (b+20)=8 → 10≤scalar (b+21) := by
        rcases hb with rfl | rfl | rfl <;> decide +kernel
      have tail21 := caps_scalar_tail width rows hc (b+21) (by omega)
      rw [we] at tail21
      change a 21 7=scalar (b+21) at tail21
      have large21 : 10≤a 21 7 := by
        rw [tail21]
        exact force (tail20.symm.trans eighth20)
      have step21seven := high_carry_step (b+21) (Q 21) 7
        (by have := hlen 21 (by decide); omega)
      change c 21 7=(a 21 7+c 21 8)/10 at step21seven
      omega
  have p20nine : (Q 20).take 9=[12,15,9,3,a 20 4,a 20 5,a 20 6,a 20 7,a 20 8] := by
    rw [take_succ_getD (Q 20) 8 (by have := hlen 20 (by decide); omega),p20eight] <;> rfl
  have p21eight : (Q 21).take 8=[9,5,13,6,8,7,a 21 6,a 21 7] := by
    rw [take_succ_getD (Q 21) 7 (by have := hlen 21 (by decide); omega),p21seven] <;> rfl
  have e20nine := caps_window_partial_edge width rows hc b hb
    20 (by decide) 9 (by decide) hw9
  change partialEdgeB 20 ((Q 20).take 9) ((Q 21).take 8) (c 20 9)=true at e20nine
  rw [p20nine,p21eight] at e20nine
  have g20nine := partial_bounds _ _ _ _ e20nine
  have out20nine := moving_output 20 _ _ _ (by decide) e20nine
  have eq20nine := congrArg (fun P : List Nat => P.getD 7 0) out20nine
  change (a 20 8+(a 20 7+(a 20 6+(a 20 5+(a 20 4)/10)/10)/10)/10)%10+
    (a 20 7+(a 20 8+c 20 9)/10)%10=a 21 7 at eq20nine
  refine ⟨hw9,?_⟩
  rcases earlier with ⟨hR,hY,hH,hZ,hC,hX⟩ | ⟨hR,hY,hH,hZ,hC,hX⟩ | ⟨hR,hY,hH,hZ,hX⟩
  · have bounds := phase20_seven_sixteen_next_bounds (a 20 7) (a 20 8) (c 20 9)
      ((a 20 7+(a 20 6+(a 20 5+(a 20 4)/10)/10)/10)/10) (a 21 7)
      hX (g20nine.1 _ (by simp)) g20nine.2 eq20nine
    exact Or.inl ⟨hR,hY,hH,hZ,hC,hX,bounds⟩
  · have bounds := phase20_seven_sixteen_next_bounds (a 20 7) (a 20 8) (c 20 9)
      ((a 20 7+(a 20 6+(a 20 5+(a 20 4)/10)/10)/10)/10) (a 21 7)
      hX (g20nine.1 _ (by simp)) g20nine.2 eq20nine
    exact Or.inr (Or.inl ⟨hR,hY,hH,hZ,hC,hX,bounds⟩)
  · have bounds := phase20_eight_seventeen_next_bounds (a 20 7) (a 20 8) (c 20 9)
      ((a 20 7+(a 20 6+(a 20 5+(a 20 4)/10)/10)/10)/10) (a 21 7)
      hX (g20nine.1 _ (by simp)) g20nine.2 eq20nine
    exact Or.inr (Or.inr ⟨hR,hY,hH,hZ,hX,bounds⟩)

end W20ScalarT240.Terminal31AThirdRemaining
