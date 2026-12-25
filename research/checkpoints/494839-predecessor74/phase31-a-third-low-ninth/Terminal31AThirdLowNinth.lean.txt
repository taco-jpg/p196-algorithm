import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.Terminal31AThirdRemaining
import P196.W20ScalarT240.Terminal31AThirdBackwardHistory

import P196.W20ScalarT240.Terminal31AThirdEighth
import P196.W20ScalarT240.Terminal31AThirdFourNinth

/-! Actual A3 R6 eighth8/9: paired original21/22 history and original20 ninth restriction.
Research source; native compilation, same-object replay and axiom audit are pending. -/
namespace W20ScalarT240.Terminal31AThirdLowNinth
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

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

private theorem phase21_cross_eighth_ne_eight_nine (v c w d t : Nat)
    (hv : v≤17) (hc : c≤1) (hd : d≤1)
    (h21 : (v+c)/10=1) (h22 : (w+d)/10=1)
    (e21 : v%10+(v+c)%10=w)
    (e22 : (w+1)%10+(9+(w+d)/10)%10=t)
    (ht : t=8 ∨ t=9) : False := by
  have bits : c=0 ∨ c=1 := by omega
  rcases bits with rfl | rfl <;> rcases ht with ht | ht <;> omega

private theorem phase21_low_eighth_exact (v c w d t : Nat)
    (hv : 7≤v) (hc : c≤1) (hd : d≤1)
    (h21 : (v+c)/10=0)
    (e21 : (v+1)%10+(v+c)%10=w)
    (e22 : w%10+(0+(w+d)/10)%10=t)
    (ht : t=8 ∨ t=9) :
    (v=8 ∧ c=0 ∧ w=17 ∧ t=8) ∨
    (v=8 ∧ c=1 ∧ w=18 ∧ t=9) ∨
    (v=9 ∧ c=0 ∧ w=9 ∧ d=0 ∧ t=9) := by
  have vs : v=7 ∨ v=8 ∨ v=9 := by omega
  have bits : c=0 ∨ c=1 := by omega
  rcases vs with rfl | rfl | rfl <;>
    rcases bits with rfl | rfl <;> rcases ht with ht | ht <;> omega

private theorem phase20_low_ninth (q r s x z c v : Nat)
    (hq : q=3 ∨ q=12) (hr : r=5 ∨ r=14) (hs : s=2 ∨ s=11)
    (hx : x=8 ∨ x=17) (hz : z≤18) (hc : c≤1) (hv : v=8 ∨ v=9)
    (he : (z+(x+(s+(r+q/10)/10)/10)/10)%10+(x+(z+c)/10)%10=v) :
    (v=8 ∧ (z=0 ∨ (x=17 ∧ z=9 ∧ c=1))) ∨
    (v=9 ∧ (z=1 ∨ z=10)) := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
    rcases hs with rfl | rfl <;> rcases hx with rfl | rfl <;>
    rcases hv with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

theorem caps_phase31_ten_nine_thirteen_A_third_six_low_ninth_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,5,11])
    (six : (rows.getD (b+23) []).getD 6 0=6)
    (selected : (rows.getD (b+23) []).getD 7 0=8 ∨
      (rows.getD (b+23) []).getD 7 0=9) :
    let Q (s : Nat) := rows.getD (b+s) []
    let a (s i : Nat) := (Q s).getD i 0
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    10≤width ∧ a 21 6=10 ∧ c 21 7=0 ∧ a 22 6=0 ∧ (a 20 7=8 ∨ a 20 7=17) ∧
    ((a 21 7=8 ∧ c 21 8=0 ∧ a 22 7=17 ∧ a 23 7=8) ∨
     (a 21 7=8 ∧ c 21 8=1 ∧ a 22 7=18 ∧ a 23 7=9) ∨
     (a 21 7=9 ∧ c 21 8=0 ∧ a 22 7=9 ∧ c 22 8=0 ∧ a 23 7=9)) ∧
    ((a 21 7=8 ∧ (a 20 8=0 ∨ (a 20 7=17 ∧ a 20 8=9 ∧ c 20 9=1))) ∨
     (a 21 7=9 ∧ (a 20 8=1 ∨ a 20 8=10))) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change 10≤width ∧ a 21 6=10 ∧ c 21 7=0 ∧ a 22 6=0 ∧ (a 20 7=8 ∨ a 20 7=17) ∧
    ((a 21 7=8 ∧ c 21 8=0 ∧ a 22 7=17 ∧ a 23 7=8) ∨
     (a 21 7=8 ∧ c 21 8=1 ∧ a 22 7=18 ∧ a 23 7=9) ∨
     (a 21 7=9 ∧ c 21 8=0 ∧ a 22 7=9 ∧ c 22 8=0 ∧ a 23 7=9)) ∧
    ((a 21 7=8 ∧ (a 20 8=0 ∨ (a 20 7=17 ∧ a 20 8=9 ∧ c 20 9=1))) ∨
     (a 21 7=9 ∧ (a 20 8=1 ∨ a 20 8=10)))
  change a 23 6=6 at six
  change a 23 7=8 ∨ a 23 7=9 at selected
  have earlier : 9≤width ∧
    ((a 23 6=5 ∧ a 21 6=9 ∧ c 21 7=1 ∧ a 22 6=9 ∧ c 22 7=0 ∧
        (a 20 7=7 ∨ a 20 7=16) ∧ 6≤a 21 7 ∧ a 21 7≤17) ∨
     (a 23 6=6 ∧ a 21 6=9 ∧ c 21 7=1 ∧ a 22 6=9 ∧ c 22 7=1 ∧
        (a 20 7=7 ∨ a 20 7=16) ∧ 6≤a 21 7 ∧ a 21 7≤17) ∨
     (a 23 6=6 ∧ a 21 6=10 ∧ c 21 7=0 ∧ a 22 6=0 ∧
        (a 20 7=8 ∨ a 20 7=17) ∧ 7≤a 21 7 ∧ a 21 7≤18)) :=
    Terminal31AThirdRemaining.caps_phase31_ten_nine_thirteen_A_third_earlier_history
      width rows hc b hb h31 h27 h25
  have hw9 : 9≤width := earlier.1
  have hlen (s : Nat) (hs : s≤23) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have backward :=
    Terminal31AThirdBackwardHistory.caps_phase31_ten_nine_thirteen_A_third_backward_history
      width rows hc b hb h31 h27 h25
  rcases backward with ⟨_,p21six,_,_,p22six,p20four,q20,r20,s20⟩
  change (Q 21).take 6=[9,5,13,6,8,7] at p21six
  change (Q 22).take 6=[18,11,6,13,16,15] at p22six
  change (Q 20).take 4=[12,15,9,3] at p20four
  change a 20 4=3 ∨ a 20 4=12 at q20
  change a 20 5=5 ∨ a 20 5=14 at r20
  change a 20 6=2 ∨ a 20 6=11 at s20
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
    21 (by decide) 8 (by decide) (by omega)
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
    22 (by decide) 8 (by decide) (by omega)
  change partialEdgeB 22 ((Q 22).take 8) ((Q 23).take 8) (c 22 8)=true at e22eight
  rw [p22eight] at e22eight
  have g22eight := partial_bounds _ _ _ _ e22eight
  have out22eight := stationary_output 22 _ _ _ (by decide) e22eight
  have eq22eight := congrArg (fun P : List Nat => P.getD 7 0) out22eight
  change (a 22 7+(a 22 6+1)/10)%10+(a 22 6+(a 22 7+c 22 8)/10)%10=
    ((Q 23).take 8).getD 7 0 at eq22eight
  have target23 : ((Q 23).take 8).getD 7 0=a 23 7 := by
    change ((Q 23).take 8).getD 7 0=(Q 23).getD 7 0
    simp only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt (by decide : 7<8)]
  rw [target23] at eq22eight
  have step22seven := high_carry_step (b+22) (Q 22) 7
    (by have := hlen 22 (by decide); omega)
  change c 22 7=(a 22 7+c 22 8)/10 at step22seven
  have low : a 21 6=10 ∧ c 21 7=0 ∧ a 22 6=0 ∧
      (a 20 7=8 ∨ a 20 7=17) ∧ 7≤a 21 7 := by
    rcases earlier.2 with first | cross | low
    · omega
    · rcases cross with ⟨_,hY,h217,hZ,h227,_,_,hi⟩
      have e21 := eq21eight
      rw [hY] at e21
      change (a 21 7)%10+(a 21 7+c 21 8)%10=a 22 7 at e21
      have e22 := eq22eight
      rw [hZ] at e22
      change (a 22 7+1)%10+(9+(a 22 7+c 22 8)/10)%10=a 23 7 at e22
      exact False.elim (phase21_cross_eighth_ne_eight_nine
        (a 21 7) (c 21 8) (a 22 7) (c 22 8) (a 23 7)
        hi g21eight.2 g22eight.2 (step21seven.symm.trans h217)
        (step22seven.symm.trans h227) e21 e22 selected)
    · rcases low with ⟨_,hY,h217,hZ,hX,hlo,_⟩
      exact ⟨hY,h217,hZ,hX,hlo⟩
  rcases low with ⟨hY,h217,hZ,hX,hlo⟩
  have e21 := eq21eight
  rw [hY] at e21
  change (a 21 7+1)%10+(a 21 7+c 21 8)%10=a 22 7 at e21
  have e22 := eq22eight
  rw [hZ] at e22
  change (a 22 7)%10+(0+(a 22 7+c 22 8)/10)%10=a 23 7 at e22
  have paired := phase21_low_eighth_exact
    (a 21 7) (c 21 8) (a 22 7) (c 22 8) (a 23 7)
    hlo g21eight.2 g22eight.2 (step21seven.symm.trans h217) e21 e22 selected
  have eighth21 : a 21 7=8 ∨ a 21 7=9 := by
    rcases paired with one | two | three <;> omega
  have p20five : (Q 20).take 5=[12,15,9,3,a 20 4] := by
    rw [take_succ_getD (Q 20) 4 (by have := hlen 20 (by decide); omega),p20four] <;> rfl
  have p20six : (Q 20).take 6=[12,15,9,3,a 20 4,a 20 5] := by
    rw [take_succ_getD (Q 20) 5 (by have := hlen 20 (by decide); omega),p20five] <;> rfl
  have p20seven : (Q 20).take 7=[12,15,9,3,a 20 4,a 20 5,a 20 6] := by
    rw [take_succ_getD (Q 20) 6 (by have := hlen 20 (by decide); omega),p20six] <;> rfl
  have p20eight : (Q 20).take 8=[12,15,9,3,a 20 4,a 20 5,a 20 6,a 20 7] := by
    rw [take_succ_getD (Q 20) 7 (by have := hlen 20 (by decide); omega),p20seven] <;> rfl
  have p20nine : (Q 20).take 9=[12,15,9,3,a 20 4,a 20 5,a 20 6,a 20 7,a 20 8] := by
    rw [take_succ_getD (Q 20) 8 (by have := hlen 20 (by decide); omega),p20eight] <;> rfl
  have e20nine := caps_window_partial_edge width rows hc b hb
    20 (by decide) 9 (by decide) hw9
  change partialEdgeB 20 ((Q 20).take 9) ((Q 21).take 8) (c 20 9)=true at e20nine
  rw [p20nine,p21eight] at e20nine
  have g20nine := partial_bounds _ _ _ _ e20nine
  have out20nine := moving_output 20 _ _ _ (by decide) e20nine
  have eq20nine := congrArg (fun P : List Nat => P.getD 7 0) out20nine
  change (a 20 8+(a 20 7+(a 20 6+(a 20 5+(a 20 4)/10)/10)/10)/10)%10+
    (a 20 7+(a 20 8+c 20 9)/10)%10=a 21 7 at eq20nine
  have ninth20 := phase20_low_ninth
    (a 20 4) (a 20 5) (a 20 6) (a 20 7) (a 20 8) (c 20 9) (a 21 7)
    q20 r20 s20 hX (g20nine.1 _ (by simp)) g20nine.2 eighth21 eq20nine
  have hw10 : 10≤width := by
    by_cases enough : 10≤width
    · exact enough
    · have we : width=9 := by omega
      have tail20 := caps_scalar_tail width rows hc (b+20) (by omega)
      rw [we] at tail20
      change a 20 8=scalar (b+20) at tail20
      have scalars : scalar (b+20)=14 ∨ scalar (b+20)=2 ∨ scalar (b+20)=8 := by
        rcases hb with rfl | rfl | rfl <;> decide +kernel
      rcases ninth20 with eight | nine <;> omega
  exact ⟨hw10,hY,h217,hZ,hX,paired,ninth20⟩

theorem caps_phase31_ten_nine_thirteen_A_third_six_width_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,5,11])
    (six : (rows.getD (b+23) []).getD 6 0=6) : 10≤width := by
  have eighth :=
    Terminal31AThirdEighth.caps_phase31_ten_nine_thirteen_A_third_eighth_history
      width rows hc b hb h31 h27 h25
  rcases eighth.2 with five | sixcases
  · have wrong : (rows.getD (b+23) []).getD 6 0=5 := five.1
    omega
  · rcases sixcases.2 with four | eight | nine
    · have originalFour : (rows.getD (b+23) []).getD 7 0=4 := four.2.2.2.1
      exact (Terminal31AThirdFourNinth.caps_phase31_ten_nine_thirteen_A_third_six_four_ninth_history
        width rows hc b hb h31 h27 h25 six originalFour).1
    · have originalEight : (rows.getD (b+23) []).getD 7 0=8 := eight.1
      exact (caps_phase31_ten_nine_thirteen_A_third_six_low_ninth_history
        width rows hc b hb h31 h27 h25 six (Or.inl originalEight)).1
    · have originalNine : (rows.getD (b+23) []).getD 7 0=9 := nine.1
      exact (caps_phase31_ten_nine_thirteen_A_third_six_low_ninth_history
        width rows hc b hb h31 h27 h25 six (Or.inr originalNine)).1

#print axioms caps_phase31_ten_nine_thirteen_A_third_six_low_ninth_history
#print axioms caps_phase31_ten_nine_thirteen_A_third_six_width_ten

end W20ScalarT240.Terminal31AThirdLowNinth
