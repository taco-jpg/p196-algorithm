import FutureNineFourTransition
import FutureNineFirstExit

namespace P196.Research.ActualNineStateMachine
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFirstExit
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

private theorem row_bit (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i ≤ N) : carry X i ≤ 1 :=
  carry_bounded X N hX.2.2.1 i hi

private theorem row_high (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) :
    carry X (N - i) = (X i + carry X (N - (i + 1))) / 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using (folded_carry_transition X N i hi hX.2.2.2.1).2

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

private theorem row_ng (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i < N) (hc : carry X N = 0) :
    nextColumns X N i = (X i + carry X i) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hind : N - 1 - i = N - (i + 1) := by omega
  simpa only [hind] using folded_emission_no_overflow X N i hi hX.2.2.2.1 hc

private theorem row_grow (X : Nat → Nat) (N i : Nat)
    (hX : Admissible N X) (hi : i + 1 < N) (hc : carry X N = 1) :
    nextColumns X N (i + 1) = (X (i + 1) + carry X (i + 1)) % 10 +
      (X i + carry X (N - (i + 1))) % 10 := by
  have hi0 : i < N := by omega
  have hind : N - 1 - i = N - (i + 1) := by omega
  have hd : extended X N (N - (i + 1)) =
      (X i + carry X (N - (i + 1))) % 10 := by
    simpa only [hind] using folded_delay_update X N i hi0 hX.2.2.2.1
  have h := folded_emission_overflow X N (i + 1) hi hc
  rw [hd] at h
  exact h

def StateBound (a p u t r al ah pl ph ul tl rl uh th rh : Nat) : Prop :=
  a ≤ 18 ∧
  p ≤ 18 ∧
  u ≤ 18 ∧
  t ≤ 18 ∧
  r ≤ 18 ∧
  al ≤ 1 ∧
  ah ≤ 1 ∧
  pl ≤ 1 ∧
  ph ≤ 1 ∧
  ul ≤ 1 ∧
  tl ≤ 1 ∧
  rl ≤ 1 ∧
  uh ≤ 1 ∧
  th ≤ 1 ∧
  rh ≤ 1

def StateValid (a p u t r al ah pl ph ul tl rl uh th rh : Nat) : Prop :=
  StateBound (a) (p) (u) (t) (r) (al) (ah) (pl) (ph) (ul) (tl) (rl) (uh) (th) (rh) ∧
  t = (u + ul) % 10 + (u + uh) % 10 ∧
  r = (t + tl) % 10 + (t + th) % 10 ∧
  9 = (r + rl) % 10 + (r + rh) % 10

def NumericStep (a0 p0 u0 t0 r0 al0 ah0 pl0 ph0 ul0 tl0 rl0 uh0 th0 rh0 a1 p1 u1 t1 r1 al1 ah1 pl1 ph1 ul1 tl1 rl1 uh1 th1 rh1 q1 : Nat) : Prop :=
  al1 = (a1 + al0) / 10 ∧
  ah0 = (a1 + ah1) / 10 ∧
  p1 = (a1 + al0) % 10 + (a0 + ah0) % 10 ∧
  pl1 = (p1 + pl0) / 10 ∧
  ph0 = (p1 + ph1) / 10 ∧
  u1 = (p1 + pl0) % 10 + (p0 + ph0) % 10 ∧
  ul1 = (u0 + ul0) / 10 ∧
  tl1 = (t0 + tl0) / 10 ∧
  rl1 = (r0 + rl0) / 10 ∧
  uh0 = (u1 + uh1) / 10 ∧
  th0 = (t1 + th1) / 10 ∧
  rh0 = (r1 + rh1) / 10 ∧
  t1 = (u1 + ul1) % 10 + (u1 + uh1) % 10 ∧
  r1 = (t1 + tl1) % 10 + (t1 + th1) % 10 ∧
  q1 = (r1 + rl1) % 10 + (r1 + rh1) % 10

def ObservedBound (A P U : Nat → Nat) (V W L i : Nat) : Prop :=
  StateBound (A (i)) (P (i)) (U (i)) (T U L (i)) (R U L (i)) (carry A ((i) + 1)) (carry A (V - ((i) + 1))) (carry P ((i) + 1)) (carry P (W - ((i) + 1))) (carry U (i)) (carry (T U L) (i)) (carry (R U L) (i)) (carry U (L - ((i) + 1))) (carry (T U L) (L - ((i) + 1))) (carry (R U L) (L - ((i) + 1)))

def ObservedValid (A P U : Nat → Nat) (V W L i : Nat) : Prop :=
  StateValid (A (i)) (P (i)) (U (i)) (T U L (i)) (R U L (i)) (carry A ((i) + 1)) (carry A (V - ((i) + 1))) (carry P ((i) + 1)) (carry P (W - ((i) + 1))) (carry U (i)) (carry (T U L) (i)) (carry (R U L) (i)) (carry U (L - ((i) + 1))) (carry (T U L) (L - ((i) + 1))) (carry (R U L) (L - ((i) + 1)))

def ObservedStep (A P U : Nat → Nat) (V W L i : Nat) : Prop :=
  NumericStep (A (i)) (P (i)) (U (i)) (T U L (i)) (R U L (i)) (carry A ((i) + 1)) (carry A (V - ((i) + 1))) (carry P ((i) + 1)) (carry P (W - ((i) + 1))) (carry U (i)) (carry (T U L) (i)) (carry (R U L) (i)) (carry U (L - ((i) + 1))) (carry (T U L) (L - ((i) + 1))) (carry (R U L) (L - ((i) + 1))) (A (i + 1)) (P (i + 1)) (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (carry A ((i + 1) + 1)) (carry A (V - ((i + 1) + 1))) (carry P ((i + 1) + 1)) (carry P (W - ((i + 1) + 1))) (carry U (i + 1)) (carry (T U L) (i + 1)) (carry (R U L) (i + 1)) (carry U (L - ((i + 1) + 1))) (carry (T U L) (L - ((i + 1) + 1))) (carry (R U L) (L - ((i + 1) + 1))) (Q U L (i + 1))

private theorem actual_snapshot_bound
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hi : i < V) : ObservedBound A P U V W L i := by
  unfold ObservedBound StateBound
  refine ⟨hA.2.2.1 i hi, hP.2.2.1 i (by omega), hU.2.2.1 i (by omega),
    hT.2.2.1 i (by omega), hR.2.2.1 i (by omega), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact row_bit A V (i + 1) hA (by omega)
  · exact row_bit A V (V - (i + 1)) hA (Nat.sub_le _ _)
  · exact row_bit P W (i + 1) hP (by omega)
  · exact row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
  · exact row_bit U L i hU (by omega)
  · exact row_bit (T U L) L i hT (by omega)
  · exact row_bit (R U L) L i hR (by omega)
  · exact row_bit U L (L - (i + 1)) hU (Nat.sub_le _ _)
  · exact row_bit (T U L) L (L - (i + 1)) hT (Nat.sub_le _ _)
  · exact row_bit (R U L) L (L - (i + 1)) hR (Nat.sub_le _ _)

theorem same_actual_nine_state
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hi : i < V)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hFrame : Frame (Q U L) L i) :
    ObservedValid A P U V W L i := by
  unfold ObservedValid StateValid
  refine ⟨actual_snapshot_bound A P U V W L i hA hP hU hT hR hWV hLW hi, ?_, ?_, ?_⟩
  · exact row_ng U L i hU (by omega) hU0
  · exact row_ng (T U L) L i hT (by omega) hT0
  · have he := row_ng (R U L) L i hR (by omega) hR0
    change Q U L i = _ at he
    rw [hFrame.1] at he
    exact he

theorem same_actual_nine_machine_step
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hi : i + 1 < V) (hFrame : Frame (Q U L) L i) :
    ObservedValid A P U V W L i ∧ ObservedBound A P U V W L (i + 1) ∧
    ObservedStep A P U V W L i ∧
    (Q U L (i + 1) = 9 ∨ Q U L (i + 1) = 14 ∨
      Q U L (i + 1) = 15 ∨ Q U L (i + 1) = 16) ∧
    (Q U L (i + 1) = 9 →
      ObservedValid A P U V W L (i + 1) ∧ Frame (Q U L) L (i + 1)) := by
  have next := frame_next_support_and_nine_preservation (Q U L) L i hQ hB (by omega)
    hQ1 hB0 hC0 hsmall hFrame
  refine ⟨same_actual_nine_state A P U V W L i hA hP hU hT hR hWV hLW (by omega)
      hU0 hT0 hR0 hFrame,
    actual_snapshot_bound A P U V W L (i + 1) hA hP hU hT hR hWV hLW hi,
    ?_, next.1, ?_⟩
  · unfold ObservedStep NumericStep
    refine ⟨row_low A (i + 1), row_high A V (i + 1) hA hi, ?_,
      row_low P (i + 1), row_high P W (i + 1) hP (by omega), ?_,
      row_low U i, row_low (T U L) i, row_low (R U L) i,
      row_high U L (i + 1) hU (by omega),
      row_high (T U L) L (i + 1) hT (by omega),
      row_high (R U L) L (i + 1) hR (by omega),
      row_ng U L (i + 1) hU (by omega) hU0,
      row_ng (T U L) L (i + 1) hT (by omega) hT0,
      row_ng (R U L) L (i + 1) hR (by omega) hR0⟩
    · have he := row_grow A V i hA hi hGrowA
      rw [hAP (i + 1) (by omega)] at he
      exact he
    · have he := row_grow P W i hP (by omega) hGrowP
      rw [hPU (i + 1) (by omega)] at he
      exact he
  · intro q9
    have hNext := next.2 q9
    exact ⟨same_actual_nine_state A P U V W L (i + 1) hA hP hU hT hR hWV hLW hi
      hU0 hT0 hR0 hNext, hNext⟩

theorem same_actual_first_exit_has_machine_trace
    (A P U : Nat → Nat) (V W L i : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hWV : W = V + 1) (hLW : L = W + 1)
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hi : i < V) (hFrame : Frame (Q U L) L i) :
    ∃ j, i < j ∧ j < L ∧
      (∀ k, i ≤ k → k < j → Frame (Q U L) L k) ∧
      (Q U L j = 14 ∨ Q U L j = 15 ∨ Q U L j = 16) ∧
      (∀ k, i ≤ k → k < j → k + 1 < V →
        ObservedValid A P U V W L k ∧ ObservedBound A P U V W L (k + 1) ∧
        ObservedStep A P U V W L k) := by
  obtain ⟨j, hij, hjL, hPrefix, values⟩ := actual_frame_has_first_exit (Q U L) L i hQ hB
    (by omega) hQ1 hB0 hC0 hsmall hFrame
  have frames : ∀ k, i ≤ k → k < j → Frame (Q U L) L k := by
    intro k hik hkj
    have hind : i + (k - i) = k := by omega
    rcases frame_interval_or_first_exit (Q U L) L i (k - i) hQ hB hQ1 hB0 hC0 hsmall
        (by omega) hFrame with hKeep | hExit
    · simpa only [hind] using hKeep.1
    · obtain ⟨r, _, hrk, _, hrval⟩ := hExit
      have q9 := hPrefix (i + r) (by omega) (by omega)
      rcases hrval with he | he | he <;> omega
  refine ⟨j, hij, hjL, frames, values, ?_⟩
  intro k hik hkj hkV
  have step := same_actual_nine_machine_step A P U V W L k hA hP hU hT hR hWV hLW
    hQ hB hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hkV (frames k hik hkj)
  exact ⟨step.1, step.2.1, step.2.2.1⟩

#print axioms same_actual_nine_state
#print axioms same_actual_nine_machine_step
#print axioms same_actual_first_exit_has_machine_trace
end P196.Research.ActualNineStateMachine
