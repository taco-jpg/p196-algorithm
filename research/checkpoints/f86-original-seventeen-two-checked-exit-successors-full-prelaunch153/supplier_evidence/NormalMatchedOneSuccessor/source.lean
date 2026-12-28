import UpperMismatchOneSuccessor
import NinePhaseElevenPorts
import UniformNineEntry

namespace P196.Research.NormalMatchedOneSuccessor
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineFourTransition
open P196.Research.UpperMismatchOneSuccessor P196.Research.NinePhaseElevenPorts
open P196.Research.UniformNineEntry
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

private theorem one_next_rows_scalar (u t r q a b c : Nat)
    (hu : u ≤ 18) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (huh : (u + a) / 10 = 1) (hth : (t + b) / 10 = 0)
    (hrh : (r + c) / 10 = 1)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = t % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10)
    (hValues : q = 9 ∨ q = 14 ∨ q = 15 ∨ q = 16) :
    OneNextRows u t r q a b c := by
  have uc : u = 9 ∨ u = 10 ∨ u = 11 ∨ u = 12 ∨ u = 13 ∨ u = 14 ∨
      u = 15 ∨ u = 16 ∨ u = 17 ∨ u = 18 := by omega
  have ac : a = 0 ∨ a = 1 := by omega
  have bc : b = 0 ∨ b = 1 := by omega
  have cc : c = 0 ∨ c = 1 := by omega
  rcases uc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases ac with rfl | rfl <;> rcases bc with rfl | rfl <;> rcases cc with rfl | rfl <;>
    subst t r q <;> simp_all [OneNextRows]

theorem same_one_frame_next_rows
    (U : Nat → Nat) (L i : Nat)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hi : i + 1 < L)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hRun : StateFrame U L i 1 4 9 1 1 0 1 0 1) :
    OneNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧ carry U (i + 1) = 0 ∧ carry (T U L) (i + 1) = 0 ∧
    carry (R U L) (i + 1) = 0 ∧ (Q U L (i + 1) = 9 → Frame (Q U L) L (i + 1)) := by
  obtain ⟨ui, ti, ri, uli, tli, rli, uhNext, thNext, rhNext, qFrame⟩ := hRun
  have future := frame_next_support_and_nine_preservation (Q U L) L i
    hQ hB (by omega) hQ1 hB0 hC0 hsmall qFrame
  have ulNext : carry U (i + 1) = 0 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 0 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i, ri, rli]
  have eu : (U (i + 1) + carry U (L - (i + 2))) / 10 = 1 := by
    have he : carry U (L - (i + 1)) =
        (U (i + 1) + carry U (L - (i + 2))) / 10 :=
      row_high U L (i + 1) hU (by omega)
    rw [uhNext] at he
    exact he.symm
  have et : (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 = 0 := by
    have he : carry (T U L) (L - (i + 1)) =
        (T U L (i + 1) + carry (T U L) (L - (i + 2))) / 10 :=
      row_high (T U L) L (i + 1) hT (by omega)
    rw [thNext] at he
    exact he.symm
  have er : (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 = 1 := by
    have he : carry (R U L) (L - (i + 1)) =
        (R U L (i + 1) + carry (R U L) (L - (i + 2))) / 10 :=
      row_high (R U L) L (i + 1) hR (by omega)
    rw [rhNext] at he
    exact he.symm
  have emitT : T U L (i + 1) = U (i + 1) % 10 +
      (U (i + 1) + carry U (L - (i + 2))) % 10 := by
    simpa only [T, ulNext, Nat.add_zero] using row_ng U L (i + 1) hU (by omega) hU0
  have emitR : R U L (i + 1) = T U L (i + 1) % 10 +
      (T U L (i + 1) + carry (T U L) (L - (i + 2))) % 10 := by
    simpa only [R, tlNext, Nat.add_zero] using row_ng (T U L) L (i + 1) hT (by omega) hT0
  have emitQ : Q U L (i + 1) = R U L (i + 1) % 10 +
      (R U L (i + 1) + carry (R U L) (L - (i + 2))) % 10 := by
    simpa only [Q, rlNext, Nat.add_zero] using row_ng (R U L) L (i + 1) hR (by omega) hR0
  have rows := one_next_rows_scalar (U (i + 1)) (T U L (i + 1))
    (R U L (i + 1)) (Q U L (i + 1))
    (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2)))
    (hU.2.2.1 (i + 1) (by omega))
    (row_bit U L (L - (i + 2)) hU (Nat.sub_le L (i + 2)))
    (row_bit (T U L) L (L - (i + 2)) hT (Nat.sub_le L (i + 2)))
    (row_bit (R U L) L (L - (i + 2)) hR (Nat.sub_le L (i + 2)))
    eu et er emitT emitR emitQ future.1
  exact ⟨rows, ulNext, tlNext, rlNext, future.2⟩

private theorem matched_one_scalar (base a low alpha beta delta p u : Nat)
    (ha : a ≤ 18) (hd : delta ≤ 1) (hp : p ≤ 9)
    (hBase : base = 4 ∨ base = 6) (hBack : beta = (a + delta) / 10)
    (hTransfer : CarryTransfer base a low alpha beta delta p)
    (hU : u = (p + 1) % 10 + 9)
    (hValues : u = 9 ∨ u = 12 ∨ u = 13 ∨ u = 14) :
    (u = 9 ∧ p = 9 ∧ a = (9 - base) + 9 * beta ∧ low = beta) ∨
    (base = 4 ∧ u = 13 ∧ p = 3 ∧ a = 9 ∧ alpha = 1 ∧ beta = 0 ∧ delta = 0 ∧ low = 1) ∨
    (base = 4 ∧ u = 14 ∧ p = 4 ∧ a = 9 * beta ∧ low = beta) := by
  have betaBit : beta ≤ 1 := by omega
  have lower : 9 * beta ≤ a := by omega
  have pmap : (u = 9 → p = 9) ∧ (u = 12 → p = 2) ∧
      (u = 13 → p = 3) ∧ (u = 14 → p = 4) := by omega
  rcases hValues with u9 | u12 | u13 | u14
  · have p9 := pmap.1 u9
    rcases hTransfer with ⟨balance, matched⟩ | leftWrap | rightWrap
    · exact Or.inl ⟨u9, p9, by omega, matched⟩
    · have bad := leftWrap.2.2.2.2.2; omega
    · have bad := rightWrap.2.2.2.2.2; omega
  · have p2 := pmap.2.1 u12
    rcases hTransfer with ⟨balance, _⟩ | leftWrap | rightWrap
    · omega
    · have bad := leftWrap.2.2.2.2.2; omega
    · have bad := rightWrap.2.2.2.2.2; omega
  · have p3 := pmap.2.2.1 u13
    rcases hTransfer with ⟨balance, _⟩ | leftWrap | rightWrap
    · omega
    · obtain ⟨a9, alpha1, beta0, delta0, low1, pbase⟩ := leftWrap
      exact Or.inr (Or.inl ⟨by omega, u13, p3, a9, alpha1, beta0, delta0, low1⟩)
    · have bad := rightWrap.2.2.2.2.2; omega
  · have p4 := pmap.2.2.2 u14
    rcases hTransfer with ⟨balance, matched⟩ | leftWrap | rightWrap
    · exact Or.inr (Or.inr ⟨by omega, u14, p4, by omega, matched⟩)
    · have bad := leftWrap.2.2.2.2.2; omega
    · have bad := rightWrap.2.2.2.2.2; omega

theorem same_matched_one_successor
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i + 1 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hBase : base = 4 ∨ base = 6) (hMatch : Matched A V i base)
    (hPi : P i = 9) (hPl : carry P (i + 1) = 1)
    (hPh : carry P (W - (i + 1)) = 0)
    (hRun : StateFrame U L i 1 4 9 1 1 0 1 0 1) :
    OneNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    ((U (i + 1) = 9 ∧ P (i + 1) = 9 ∧ Matched A V (i + 1) (9 - base)) ∨
     (base = 4 ∧ U (i + 1) = 13 ∧ P (i + 1) = 3 ∧ A (i + 1) = 9 ∧
       carry A (V - i) = 1 ∧ carry A (V - (i + 1)) = 0 ∧
       carry A (V - (i + 2)) = 0 ∧ carry A (i + 2) = 1 ∧
       StateFrame U L (i + 1) 13 7 14 0 0 0 1 0 1) ∨
     (base = 4 ∧ U (i + 1) = 14 ∧ P (i + 1) = 4 ∧ Matched A V (i + 1) 0)) := by
  obtain ⟨rows, ul, tl, rl, nextFrame⟩ := same_one_frame_next_rows U L i hU hT hR hQ hB
    (by omega) hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun
  have transfer := same_matched_ancestor_transfer A P V i base hA hi hGrowA hAP
    (by omega) hMatch
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  have backP : 0 = (P (i + 1) + carry P (W - (i + 2))) / 10 := by
    have e := row_high P W (i + 1) hP (by omega)
    rw [hPh] at e
    exact e
  have pSmall : P (i + 1) ≤ 9 := by omega
  have emitU : U (i + 1) = (P (i + 1) + 1) % 10 + 9 := by
    have e := row_grow P W i hP (by omega) hGrowP
    rw [hPU (i + 1) (by omega), hPi, hPl, hPh] at e
    exact e
  have values : U (i + 1) = 9 ∨ U (i + 1) = 12 ∨ U (i + 1) = 13 ∨ U (i + 1) = 14 := by
    rcases rows with h | h | h | h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
    · exact Or.inr (Or.inr (Or.inl h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
    · exact Or.inr (Or.inr (Or.inr h.1))
  have ports := matched_one_scalar base (A (i + 1)) (carry A (i + 2))
    (carry A (V - i)) (carry A (V - (i + 1))) (carry A (V - (i + 2)))
    (P (i + 1)) (U (i + 1)) (hA.2.2.1 (i + 1) hi)
    (row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)) pSmall hBase backA transfer emitU values
  refine ⟨rows, ?_⟩
  rcases ports with normal | lower | zero
  · obtain ⟨u9, p9, balance, matched⟩ := normal
    exact Or.inl ⟨u9, p9, balance, matched⟩
  · obtain ⟨b4, u13, p3, a9, alpha1, beta0, delta0, low1⟩ := lower
    have chosen : T U L (i + 1) = 7 ∧ R U L (i + 1) = 14 ∧ Q U L (i + 1) = 9 ∧
        carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 0 ∧
        carry (R U L) (L - (i + 2)) = 1 := by
      rcases rows with h | h | h | h | h | h
      · have bad := h.1; omega
      · have bad := h.1; omega
      · exact h.2
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
    obtain ⟨t7, r14, q9, uh1, th0, rh1⟩ := chosen
    exact Or.inr (Or.inl ⟨b4, u13, p3, a9, alpha1, beta0, delta0, low1,
      u13, t7, r14, ul, tl, rl, uh1, th0, rh1, nextFrame q9⟩)
  · obtain ⟨b4, u14, p4, balance, matched⟩ := zero
    exact Or.inr (Or.inr ⟨b4, u14, p4, by simpa only [Nat.zero_add] using balance, matched⟩)

theorem same_eleven_one_successor
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i + 2 < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hBase : base = 3 ∨ base = 5) (hMatch : Matched A V i base)
    (hPi : P i = 11) (hRun : RunFrame U L i) (hOne : U (i + 1) = 1) :
    P (i + 1) = 9 ∧ Matched A V (i + 1) (9 - base) ∧
    StateFrame U L (i + 1) 1 4 9 1 1 0 1 0 1 ∧
    ((U (i + 2) = 9 ∧ P (i + 2) = 9 ∧ Matched A V (i + 2) base ∧ Q U L (i + 2) = 16) ∨
     (base = 5 ∧ U (i + 2) = 13 ∧ P (i + 2) = 3 ∧ A (i + 2) = 9 ∧
       carry A (V - (i + 1)) = 1 ∧ carry A (V - (i + 2)) = 0 ∧
       carry A (V - (i + 3)) = 0 ∧ carry A (i + 3) = 1 ∧
       StateFrame U L (i + 2) 13 7 14 0 0 0 1 0 1) ∨
     (base = 5 ∧ U (i + 2) = 14 ∧ P (i + 2) = 4 ∧ Matched A V (i + 2) 0)) := by
  have ports := same_phase_eleven_ports A P U V W i base hA hP hWV (by omega)
    hGrowA hGrowP hAP hPU hBase hMatch.1 hMatch.2 hPi
  obtain ⟨p9, balance, matched, _, nextPh0⟩ := ports.2.1 hOne
  have nextMatch : Matched A V (i + 1) (9 - base) := ⟨by omega, matched⟩
  have currentRows := (same_run_frame_next_rows U L i hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun).1
  have chosen : T U L (i + 1) = 4 ∧ R U L (i + 1) = 9 ∧ Q U L (i + 1) = 9 ∧
      carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 0 ∧
      carry (R U L) (L - (i + 2)) = 1 := by
    rcases currentRows with h | h | h | h | h | h | h
    · exact h.2
    · have bad := h.1; omega
    · have bad := h.1; omega
    · have bad := h.1; omega
    · have bad := h.1; omega
    · have bad := h.1; omega
    · have bad := h.1; omega
  obtain ⟨t4, r9, q9, uh1, th0, rh1⟩ := chosen
  obtain ⟨ui, ti, ri, uli, tli, rli, _, _, _, qframe⟩ := hRun
  have ul : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tl : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i, ti, tli]
  have rl : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i, ri, rli]
  have qNextFrame := (frame_next_support_and_nine_preservation (Q U L) L i hQ hB
    (by omega) hQ1 hB0 hC0 hsmall qframe).2 q9
  have nextState : StateFrame U L (i + 1) 1 4 9 1 1 0 1 0 1 :=
    ⟨hOne, t4, r9, ul, tl, rl, uh1, th0, rh1, qNextFrame⟩
  have pl : carry P (i + 1) = 1 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have nextPl : carry P ((i + 1) + 1) = 1 := by rw [row_low P (i + 1), p9, pl]
  have nextBase : 9 - base = 4 ∨ 9 - base = 6 := by omega
  obtain ⟨nextRows, nextPorts⟩ := same_matched_one_successor A P U V W L (i + 1) (9 - base)
    hA hP hU hT hR hQ hB hWV hLW (by omega) hGrowA hGrowP hAP hPU
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall nextBase nextMatch p9 nextPl nextPh0 nextState
  have backBase : 9 - (9 - base) = base := by omega
  simp only [Nat.add_assoc, backBase] at nextPorts nextRows
  refine ⟨p9, nextMatch, nextState, ?_⟩
  rcases nextPorts with normal | lower | zero
  · obtain ⟨u9, p9next, m⟩ := normal
    have q16 : Q U L (i + 2) = 16 := by
      rcases nextRows with h | h | h | h | h | h
      · exact h.2.2.2.1
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
    exact Or.inl ⟨u9, p9next, m, q16⟩
  · obtain ⟨b4, u13, p3, a9, alpha1, beta0, delta0, low1, frame13⟩ := lower
    exact Or.inr (Or.inl ⟨by omega, u13, p3, a9, alpha1, beta0, delta0, low1, frame13⟩)
  · obtain ⟨b4, u14, p4, m⟩ := zero
    exact Or.inr (Or.inr ⟨by omega, u14, p4, m⟩)

#print axioms same_one_frame_next_rows
#print axioms same_matched_one_successor
#print axioms same_eleven_one_successor
end P196.Research.NormalMatchedOneSuccessor
