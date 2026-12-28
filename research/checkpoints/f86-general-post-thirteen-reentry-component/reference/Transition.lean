import NineMatchedAncestorPorts
import FutureNineTwoObstruction
import UniformNineEntry

namespace P196.Research.FutureNineTwoTransition
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineTwoObstruction
open P196.Research.UniformNineEntry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

private theorem row_low (X : Nat → Nat) (i : Nat) :
    carry X (i + 1) = (X i + carry X i) / 10 := rfl

def FourFrame (U : Nat → Nat) (L i : Nat) : Prop :=
  U i = 4 ∧ T U L i = 9 ∧ R U L i = 9 ∧
  carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧
  carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧
  carry (R U L) (L - (i + 1)) = 1 ∧ Frame (Q U L) L i

def TwoNextRows (u t r q uh th rh : Nat) : Prop :=
  (u = 3 ∧ t = 8 ∧ r = 17 ∧ q = 14 ∧ uh = 1 ∧ th = 0 ∧ rh = 0) ∨
  (u = 3 ∧ t = 8 ∧ r = 17 ∧ q = 15 ∧ uh = 1 ∧ th = 0 ∧ rh = 1) ∨
  (u = 3 ∧ t = 8 ∧ r = 18 ∧ q = 16 ∧ uh = 1 ∧ th = 1 ∧ rh = 0) ∨
  (u = 4 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ uh = 0 ∧ th = 0 ∧ rh = 1) ∨
  (u = 9 ∧ t = 9 ∧ r = 9 ∧ q = 9 ∧ uh = 0 ∧ th = 0 ∧ rh = 1)

theorem same_two_phase_transition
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
    (hBase : base ≤ 2) (hMatch : Matched A V i base)
    (hPi : P i = 2) (hRun : RunFrame U L i) :
    TwoNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) ∧
    TwoPorts base (A (i + 1)) (carry A (i + 2)) (carry A (V - i))
      (carry A (V - (i + 1))) (carry A (V - (i + 2)))
      (P (i + 1)) (carry P (W - (i + 1))) (U (i + 1)) ∧
    carry P (i + 1) = 0 ∧
    (U (i + 1) = 9 → RunFrame U L (i + 1) ∧ Matched A V (i + 1) (7 - base)) ∧
    (U (i + 1) = 4 → FourFrame U L (i + 1)) := by
  obtain ⟨ports, plNext⟩ := same_two_phase_ancestor_ports A P U V W i base hA hP
    hWV hi hGrowA hGrowP hAP hPU hBase hMatch hPi
  obtain ⟨rows, preserveNine⟩ := same_run_frame_next_rows U L i hU hT hR hQ hB
    (by omega) hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun
  obtain ⟨ui, ti, ri, uli, tli, rli, uhNext, thNext, rhNext, qFrame⟩ := hRun
  have future := frame_next_support_and_nine_preservation (Q U L) L i hQ hB
    (by omega) hQ1 hB0 hC0 hsmall qFrame
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i, ri, rli]
  have uLower : 2 ≤ U (i + 1) := ports.2.1
  have notTwo : U (i + 1) ≠ 2 := by
    intro u2
    have selected : U (i + 1) = 2 ∧ T U L (i + 1) = 6 ∧ R U L (i + 1) = 14 ∧
        Q U L (i + 1) = 9 ∧ carry U (L - (i + 2)) = 1 ∧
        carry (T U L) (L - (i + 2)) = 1 ∧ carry (R U L) (L - (i + 2)) = 1 := by
      rcases rows with h | h | h | h | h | h | h
      · have bad := h.1; omega
      · exact h
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
    obtain ⟨_, t6, r14, q9, uh1, th1, rh1⟩ := selected
    have p0 : P (i + 1) = 0 := (ports.2.2.1 u2).1
    exact zero_predecessor_two_row_impossible P U W L (i + 1) hP hU hT hR hQ hB
      hLW (by omega) hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall
      p0 u2 t6 r14 ulNext tlNext rlNext uh1 th1 rh1 (future.2 q9)
  have reduced : TwoNextRows (U (i + 1)) (T U L (i + 1)) (R U L (i + 1)) (Q U L (i + 1))
      (carry U (L - (i + 2))) (carry (T U L) (L - (i + 2))) (carry (R U L) (L - (i + 2))) := by
    rcases rows with h | h | h | h | h | h | h
    · have bad := h.1; omega
    · exact False.elim (notTwo h.1)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  refine ⟨reduced, ports, plNext, ?_, ?_⟩
  · intro u9
    have port := ports.2.2.2.2.2 u9
    exact ⟨preserveNine u9, port.2.1, port.2.2.1⟩
  · intro u4
    have selected : U (i + 1) = 4 ∧ T U L (i + 1) = 9 ∧ R U L (i + 1) = 9 ∧
        Q U L (i + 1) = 9 ∧ carry U (L - (i + 2)) = 0 ∧
        carry (T U L) (L - (i + 2)) = 0 ∧ carry (R U L) (L - (i + 2)) = 1 := by
      rcases rows with h | h | h | h | h | h | h
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · have bad := h.1; omega
      · exact h
      · have bad := h.1; omega
    obtain ⟨_, t9, r9, q9, uh0, th0, rh1⟩ := selected
    exact ⟨u4, t9, r9, ulNext, tlNext, rlNext, uh0, th0, rh1, future.2 q9⟩

#print axioms same_two_phase_transition
end P196.Research.FutureNineTwoTransition

