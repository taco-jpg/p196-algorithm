import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.ExceptionalHead
import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.MovingNineTail
import P196.W20ScalarT240.Terminal20To22Profile
import P196.W20ScalarT240.Terminal31AFirstTwoPriorHistories

/-!
The original21 seventh2/H21(7)=0 arm gives an original20 moving regular-nine
witness at depth8. Width8 follows from the actual21 scalar tail. The source20
fifth3/12 and sixth4/13 domains remain independent until the full low-carry
calculation; no source20 carry at depth6 or7 is chosen.
A thin original A1 consumer then retains the single paired21/22 prior history.
Source-only: no compiler, replay, census, archive or ref action.
-/
namespace W20ScalarT240.Terminal31AFirstUniquePriorHistory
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

private theorem phase20_three_twelve_to_seven (q r c : Nat)
    (hq : q=3 ∨ q=12) (hr : r≤18) (hc : c≤1)
    (he : (r+q/10)%10+(q+(r+c)/10)%10=7) :
    r=4 ∨ r=13 := by
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem phase20_three_twelve_to_two (q r c : Nat)
    (hq : q=3 ∨ q=12) (hr : r≤18) (hc : c≤1)
    (he : (r+q/10)%10+(q+(r+c)/10)%10=2) :
    q=12 ∧ r=9 ∧ c=0 := by
  have bits : (r+c)/10=0 ∨ (r+c)/10=1 := by omega
  rcases hq with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

private theorem caps_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (t : Nat) (ht : t < 240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) []) = true := by
  have hh := hc
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

private theorem phase20_four_thirteen_to_seven (r z c : Nat)
    (hr : r=4 ∨ r=13) (hz : z≤18) (hc : c≤1)
    (he : (z+r/10)%10+(r+(z+c)/10)%10=7) : z=3 ∨ z=12 := by
  have bits : (z+c)/10=0 ∨ (z+c)/10=1 := by omega
  rcases hr with rfl | rfl <;> rcases bits with bit | bit <;>
    simp [bit] at he <;> omega

theorem caps_phase21_seven_seven_two_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h21 : (rows.getD (b+21) []).take 7=[9,5,13,6,7,7,2])
    (h217 : highCarry (b+21) (rows.getD (b+21) []) 7=0) : False := by
  let Q (s : Nat) := rows.getD (b+s) []
  let a (s i : Nat) := (Q s).getD i 0
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change (Q 21).take 7=[9,5,13,6,7,7,2] at h21
  change c 21 7=0 at h217
  have hlen (s : Nat) (hs : s≤21) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s) (by omega)).source_length
  have hw7 : 7≤width := by
    have count := congrArg List.length h21
    simp only [List.length_take,List.length_cons,List.length_nil] at count
    have := hlen 21 (by decide)
    omega
  have seventh21 := getD_from_take (Q 21) _ 7 h21 6 (by decide)
  change a 21 6=2 at seventh21
  have hw8 : 8≤width := by
    by_cases wide : 8≤width
    · exact wide
    · have exactwidth : width=7 := by omega
      have tail := caps_scalar_tail width rows hc (b+21) (by omega)
      rw [exactwidth] at tail
      change a 21 6=scalar (b+21) at tail
      have different : scalar (b+21)≠2 := by
        rcases hb with rfl | rfl | rfl <;> decide +kernel
      exact False.elim (different (tail.symm.trans seventh21))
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
  have p21five : (Q 21).take 5=[9,5,13,6,7] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 5) h21
  have p21six : (Q 21).take 6=[9,5,13,6,7,7] := by
    simpa [List.take_take] using congrArg (fun P : List Nat => P.take 6) h21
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
    (a 20 4+(a 20 5+c 20 6)/10)%10=7 at eq20six
  have sixth20 := phase20_three_twelve_to_seven (a 20 4) (a 20 5) (c 20 6)
    fifth20 (g20six.1 _ (by simp)) g20six.2 eq20six
  have p20seven : (Q 20).take 7=[12,15,9,3,a 20 4,a 20 5,a 20 6] := by
    rw [take_succ_getD (Q 20) 6
      (by have := hlen 20 (by decide); omega),p20six] <;> rfl
  have e20seven := caps_window_partial_edge width rows hc b hb
    20 (by decide) 7 (by decide) hw7
  change partialEdgeB 20 ((Q 20).take 7) ((Q 21).take 6) (c 20 7)=true at e20seven
  rw [p20seven,p21six] at e20seven
  have g20seven := partial_bounds _ _ _ _ e20seven
  have out20seven := moving_output 20 _ _ _ (by decide) e20seven
  have eq20seven := congrArg (fun P : List Nat => P.getD 5 0) out20seven
  change (a 20 6+(a 20 5+(a 20 4)/10)/10)%10+
    (a 20 5+(a 20 6+c 20 7)/10)%10=7 at eq20seven
  have lowsix : (a 20 5+(a 20 4)/10)/10=(a 20 5)/10 := by
    rcases fifth20 with hq | hq <;> rcases sixth20 with hr | hr <;>
      rw [hq,hr] <;> rfl
  rw [lowsix] at eq20seven
  have seventh20 := phase20_four_thirteen_to_seven (a 20 5) (a 20 6) (c 20 7)
    sixth20 (g20seven.1 _ (by simp)) g20seven.2 eq20seven
  have p20eight : (Q 20).take 8=[12,15,9,3,a 20 4,a 20 5,a 20 6,a 20 7] := by
    rw [take_succ_getD (Q 20) 7
      (by have := hlen 20 (by decide); omega),p20seven] <;> rfl
  have e20eight := caps_window_partial_edge width rows hc b hb
    20 (by decide) 8 (by decide) hw8
  change partialEdgeB 20 ((Q 20).take 8) ((Q 21).take 7) (c 20 8)=true at e20eight
  rw [p20eight,h21] at e20eight
  have g20eight := partial_bounds _ _ _ _ e20eight
  have out20eight := moving_output 20 _ _ _ (by decide) e20eight
  have eq20eight := congrArg (fun P : List Nat => P.getD 6 0) out20eight
  change (a 20 7+(a 20 6+(a 20 5+(a 20 4)/10)/10)/10)%10+
    (a 20 6+(a 20 7+c 20 8)/10)%10=2 at eq20eight
  rw [lowsix] at eq20eight
  have lowseven : (a 20 6+(a 20 5)/10)/10=(a 20 6)/10 := by
    rcases sixth20 with hr | hr <;> rcases seventh20 with hz | hz <;>
      rw [hr,hz] <;> rfl
  rw [lowseven] at eq20eight
  have witness := phase20_three_twelve_to_two (a 20 6) (a 20 7) (c 20 8)
    seventh20 (g20eight.1 _ (by simp)) g20eight.2 eq20eight
  have ports : leftLow (b+20) (cut (b+20))=1 ∧
      clock (b+20)=1 ∧ advance (b+20)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have full := caps_edge width rows hc (b+20) (by omega)
  have next : (b+20+1)%240=b+21 := by omega
  rw [next] at full
  change edgeB width (b+20) (Q 20) (Q 21)=true at full
  have source_nine : (Q 20).getD (8-1) 0=9 := by
    change a 20 7=9
    exact witness.2.1
  have source_low : lowCarry (b+20) (Q 20) 8=1 := by
    change (norm ((Q 20).take 8) (leftLow (b+20) (cut (b+20)))).2=1
    rw [p20eight,ports.1,witness.1,witness.2.1]
    rcases fifth20 with hq | hq <;> rcases sixth20 with hr | hr <;>
      rw [hq,hr] <;> rfl
  exact MovingNineTail.moving_nine_tail_impossible
    width (b+20) (b+21) (Q 20) (Q 21) 8 full ports.2.1 ports.2.2
    (by decide) hw8 source_nine source_low witness.2.2 h217

theorem caps_phase31_ten_nine_thirteen_A_first_unique_prior_history
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h31 : (rows.getD (b+31) []).take 5=[8,10,10,9,13])
    (h27 : (rows.getD (b+27) []).take 5=[14,13,6,4,6])
    (h25 : (rows.getD (b+25) []).take 5=[8,12,10,1,1]) :
    let Q (s : Nat) := rows.getD (b+s) []
    let c (s k : Nat) := highCarry (b+s) (Q s) k
    8≤width ∧
    (Q 21).take 7=[9,5,13,6,7,7,6] ∧ c 21 5=0 ∧ c 21 6=0 ∧ c 21 7=1 ∧
    (Q 22).take 7=[18,11,6,13,14,14,13] := by
  let Q (s : Nat) := rows.getD (b+s) []
  let c (s k : Nat) := highCarry (b+s) (Q s) k
  change 8≤width ∧
    (Q 21).take 7=[9,5,13,6,7,7,6] ∧ c 21 5=0 ∧ c 21 6=0 ∧ c 21 7=1 ∧
    (Q 22).take 7=[18,11,6,13,14,14,13]
  have prior := Terminal31AFirstTwoPriorHistories.caps_phase31_ten_nine_thirteen_A_first_two_prior_histories
    width rows hc b hb h31 h27 h25
  refine ⟨prior.1,?_⟩
  rcases prior.2 with low | high
  · exact False.elim
      (caps_phase21_seven_seven_two_zero_excluded width rows hc b hb low.1 low.2.2.2.1)
  · exact high

#print axioms caps_phase21_seven_seven_two_zero_excluded
#print axioms caps_phase31_ten_nine_thirteen_A_first_unique_prior_history
end W20ScalarT240.Terminal31AFirstUniquePriorHistory
