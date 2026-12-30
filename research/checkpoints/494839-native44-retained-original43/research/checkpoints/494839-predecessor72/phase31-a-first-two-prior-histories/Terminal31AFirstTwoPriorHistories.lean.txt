import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.Terminal20To22Profile
import P196.W20ScalarT240.Terminal20ThreeTwelveNineTwoCut
import P196.W20ScalarT240.Terminal31AFirstBackwardHistory

/-!
A generic original21 six-prefix obstruction and its thin original A1 consumer.
The original21 prefix itself gives width6; its actual scalar tail excludes
width6, permitting the source20 depth7 crop. The exact source20 history is
derived before invoking the generic original20 obstruction.
All retained actual21/22 carry pairs remain paired; H26(6) is not selected.
Source-only: no compiler, replay, census, archive or ref action.
-/
namespace W20ScalarT240.Terminal31AFirstTwoPriorHistories
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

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

private theorem getD_from_take (Q P : List Nat) (n : Nat)
    (h : Q.take n=P) (j : Nat) (hj : j<n) :
    Q.getD j 0=P.getD j 0 := by
  have obs := congrArg (fun R : List Nat => R.getD j 0) h
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hj] using obs

private theorem phase20_third_zero_profiles (p c Z : Nat)
    (hp : p≤18) (hc : c≤1) (hZ : Z=13 ∨ Z=17)
    (hq : (p+c)/10=0)
    (he : (p+1)%10+(9+(p+c)/10)%10=Z) :
    (Z=13 ∧ p=3) ∨ (Z=17 ∧ p=7) := by
  rw [hq] at he
  simp at he
  rcases hZ with thirteen | seventeen <;> omega

private theorem phase20_three_six_fifth (q c : Nat)
    (hq : q≤18) (hc : c≤1)
    (he : q%10+(3+(q+c)/10)%10=6) : q=3 ∨ q=12 := by
  have bits : (q+c)/10=0 ∨ (q+c)/10=1 := by omega
  rcases bits with bit | bit <;> simp [bit] at he <;> omega

private theorem phase20_three_twelve_to_two (q r c : Nat)
    (hq : q=3 ∨ q=12) (hr : r≤18) (hc : c≤1)
    (he : (r+q/10)%10+(q+(r+c)/10)%10=2) :
    q=12 ∧ r=9 ∧ c=0 := by
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase20_nine_to_twelve_seventeen (z c U : Nat)
    (hz : z≤18) (hc : c≤1) (hU : U=12 ∨ U=17)
    (zero : (z+c)/10=0)
    (he : (z+1)%10+(9+(z+c)/10)%10=U) :
    (U=12 ∧ z=2) ∨ (U=17 ∧ z=7) := by
  simp [zero] at he
  rcases hU with twelve | seventeen <;> omega

theorem caps_phase21_prefix_ne_thirteen_six_two_twelve
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) :
    (rows.getD (b+21) []).take 6≠[9,5,13,6,2,12] := by
  intro h21
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 21).take 6=[9,5,13,6,2,12] at h21
  have hlen (s : Nat) (hs : s≤21) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hw6 : 6≤width := by
    have count := congrArg List.length h21
    simp only [List.length_take,List.length_cons,List.length_nil] at count
    have := hlen 21 (by decide)
    omega
  have sixth21 := getD_from_take (Q 21) _ 6 h21 5 (by decide)
  change a 21 5=12 at sixth21
  have hw7 : 7≤width := by
    by_cases wide : 7≤width
    · exact wide
    · have exactwidth : width=6 := by omega
      have tail := caps_scalar_tail width rows hc (b+21) (by omega)
      rw [exactwidth] at tail
      change a 21 5=scalar (b+21) at tail
      have different : scalar (b+21)≠12 := by
        rcases hb with rfl | rfl | rfl <;> decide +kernel
      exact False.elim (different (tail.symm.trans sixth21))
  have original := Terminal20To22Profile.caps_phase20_to22_profile width rows hc b hb
  have second20 : a 20 1=15 := original.1
  have third20 : a 20 2=9 := original.2.1
  have high20three : c 20 3=0 := original.2.2.1
  have head := caps_head_bulk_except45 width rows hc (b+20) (by omega) (by omega)
  have headValue : (leftRow (b+20)).getD (cut (b+20)%20) 0=12 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have head20 : a 20 0=12 := head.trans headValue
  have p20three : (Q 20).take 3=[12,15,9] := by
    have hh := three_prefix (Q 20) (by have := hlen 20 (by decide); omega)
    change (Q 20).take 3=[a 20 0,a 20 1,a 20 2] at hh
    simpa only [head20,second20,third20] using hh
  have p20four : (Q 20).take 4=[12,15,9,a 20 3] := by
    rw [take_succ_getD (Q 20) 3
      (by have := hlen 20 (by decide); omega),p20three] <;> rfl
  have p21three : (Q 21).take 3=[9,5,13] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 3) h21
  have p21four : (Q 21).take 4=[9,5,13,6] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 4) h21
  have p21five : (Q 21).take 5=[9,5,13,6,2] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 5) h21
  have e20four := caps_window_partial_edge width rows hc b hb
    20 (by decide) 4 (by decide) (by omega)
  change partialEdgeB 20 ((Q 20).take 4) ((Q 21).take 3) (c 20 4)=true at e20four
  rw [p20four,p21three] at e20four
  have g20four := partial_bounds _ _ _ _ e20four
  have out20four := moving_output 20 _ _ _ (by decide) e20four
  have eq20four := congrArg (fun P : List Nat => P.getD 2 0) out20four
  change (a 20 3+1)%10+(9+(a 20 3+c 20 4)/10)%10=13 at eq20four
  have step20three := high_carry_step (b+20) (Q 20) 3
    (by have := hlen 20 (by decide); omega)
  change c 20 3=(a 20 3+c 20 4)/10 at step20three
  have domain20four := phase20_third_zero_profiles (a 20 3) (c 20 4) 13
    (g20four.1 _ (by simp)) g20four.2 (Or.inl rfl)
    (step20three.symm.trans high20three) eq20four
  have fourth20 : a 20 3=3 := by rcases domain20four with low | high <;> omega
  rw [fourth20] at p20four
  have p20five : (Q 20).take 5=[12,15,9,3,a 20 4] := by
    rw [take_succ_getD (Q 20) 4
      (by have := hlen 20 (by decide); omega),p20four] <;> rfl
  have e20five := caps_window_partial_edge width rows hc b hb
    20 (by decide) 5 (by decide) (by omega)
  change partialEdgeB 20 ((Q 20).take 5) ((Q 21).take 4) (c 20 5)=true at e20five
  rw [p20five,p21four] at e20five
  have g20five := partial_bounds _ _ _ _ e20five
  have out20five := moving_output 20 _ _ _ (by decide) e20five
  have eq20five := congrArg (fun P : List Nat => P.getD 3 0) out20five
  change (a 20 4)%10+(3+(a 20 4+c 20 5)/10)%10=6 at eq20five
  have fifth20 := phase20_three_six_fifth (a 20 4) (c 20 5)
    (g20five.1 _ (by simp)) g20five.2 eq20five
  have p20six : (Q 20).take 6=[12,15,9,3,a 20 4,a 20 5] := by
    rw [take_succ_getD (Q 20) 5
      (by have := hlen 20 (by decide); omega),p20five] <;> rfl
  have e20six := caps_window_partial_edge width rows hc b hb
    20 (by decide) 6 (by decide) (by omega)
  change partialEdgeB 20 ((Q 20).take 6) ((Q 21).take 5) (c 20 6)=true at e20six
  rw [p20six,p21five] at e20six
  have g20six := partial_bounds _ _ _ _ e20six
  have out20six := moving_output 20 _ _ _ (by decide) e20six
  have eq20six := congrArg (fun P : List Nat => P.getD 4 0) out20six
  change (a 20 5+(a 20 4)/10)%10+
    (a 20 4+(a 20 5+c 20 6)/10)%10=2 at eq20six
  have profile := phase20_three_twelve_to_two (a 20 4) (a 20 5) (c 20 6)
    fifth20 (g20six.1 _ (by simp)) g20six.2 eq20six
  have p20seven : (Q 20).take 7=[12,15,9,3,12,9,a 20 6] := by
    rw [take_succ_getD (Q 20) 6
      (by have := hlen 20 (by decide); omega),p20six,profile.1,profile.2.1] <;> rfl
  have e20seven := caps_window_partial_edge width rows hc b hb
    20 (by decide) 7 (by decide) hw7
  change partialEdgeB 20 ((Q 20).take 7) ((Q 21).take 6) (c 20 7)=true at e20seven
  rw [p20seven,h21] at e20seven
  have g20seven := partial_bounds _ _ _ _ e20seven
  have out20seven := moving_output 20 _ _ _ (by decide) e20seven
  have eq20seven := congrArg (fun P : List Nat => P.getD 5 0) out20seven
  change (a 20 6+1)%10+(9+(a 20 6+c 20 7)/10)%10=12 at eq20seven
  have step20six := high_carry_step (b+20) (Q 20) 6
    (by have := hlen 20 (by decide); omega)
  change c 20 6=(a 20 6+c 20 7)/10 at step20six
  have seventhdata := phase20_nine_to_twelve_seventeen (a 20 6) (c 20 7) 12
    (g20seven.1 _ (by simp)) g20seven.2 (Or.inl rfl)
    (step20six.symm.trans profile.2.2) eq20seven
  have seventh20 : a 20 6=2 := by rcases seventhdata with low | high <;> omega
  have excluded : (Q 20).take 7=[12,15,9,3,12,9,2] := by
    simpa only [seventh20] using p20seven
  exact Terminal20ThreeTwelveNineTwoCut.caps_phase20_prefix_ne_three_twelve_nine_two
    width rows hc b hb excluded

theorem caps_phase31_ten_nine_thirteen_A_first_two_prior_histories
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,1,1]) :
    let Q (s : Nat) := rows.getD (b+s) []
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    8≤width ∧
    (((Q 21).take 7=[9,5,13,6,7,7,2] ∧ c 21 5=0 ∧ c 21 6=0 ∧ c 21 7=0 ∧
      (Q 22).take 7=[18,11,6,13,14,14,4]) ∨
     ((Q 21).take 7=[9,5,13,6,7,7,6] ∧ c 21 5=0 ∧ c 21 6=0 ∧ c 21 7=1 ∧
      (Q 22).take 7=[18,11,6,13,14,14,13])) := by
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change 8≤width ∧
    (((Q 21).take 7=[9,5,13,6,7,7,2] ∧ c 21 5=0 ∧ c 21 6=0 ∧ c 21 7=0 ∧
      (Q 22).take 7=[18,11,6,13,14,14,4]) ∨
     ((Q 21).take 7=[9,5,13,6,7,7,6] ∧ c 21 5=0 ∧ c 21 6=0 ∧ c 21 7=1 ∧
      (Q 22).take 7=[18,11,6,13,14,14,13]))
  have prior := Terminal31AFirstBackwardHistory.caps_phase31_ten_nine_thirteen_A_first_backward_history
    width rows hc b hb h31 h27 h25
  refine ⟨prior.1,?_⟩
  rcases prior.2 with first | second | third
  · have forbidden : (Q 21).take 6=[9,5,13,6,2,12] := by
      simpa [List.take_take] using congrArg (fun P : List Nat => P.take 6) first.1
    exact False.elim
      (caps_phase21_prefix_ne_thirteen_six_two_twelve width rows hc b hb forbidden)
  · exact Or.inl second
  · exact Or.inr third

#print axioms caps_phase21_prefix_ne_thirteen_six_two_twelve
#print axioms caps_phase31_ten_nine_thirteen_A_first_two_prior_histories
end W20ScalarT240.Terminal31AFirstTwoPriorHistories
