import NormalMatchedOneSuccessor

namespace P196.Research.UniformOneBoundary
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineFourTransition
open P196.Research.NinePhaseElevenPorts P196.Research.UniformNineEntry
open P196.Research.NormalMatchedOneSuccessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem matched_terminal_room
    (A : Nat → Nat) (V i base : Nat)
    (hi : i < V) (hA0 : A 0 ≤ 9) (hGrowA : carry A V = 1)
    (hMatch : Matched A V i base) : i + 1 < V := by
  have first : carry A 1 = 0 := by
    change (A 0 + 0) / 10 = 0
    exact Nat.div_eq_of_lt (by omega)
  have notLast : i + 1 ≠ V := by
    intro edge
    have reflectedIndex : V - i = 1 := by omega
    have same := hMatch.2
    rw [edge, reflectedIndex, hGrowA, first] at same
    omega
  omega

theorem same_eleven_one_successor_with_boundary
    (A P U : Nat → Nat) (V W L i base : Nat)
    (hA : Admissible V A) (hP : Admissible W P) (hU : Admissible L U)
    (hT : Admissible L (T U L)) (hR : Admissible L (R U L))
    (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hWV : W = V + 1) (hLW : L = W + 1) (hi : i < V)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ j, j < V + 1 → nextColumns A V j = P j)
    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)
    (hU0 : carry U L = 0) (hT0 : carry (T U L) L = 0)
    (hR0 : carry (R U L) L = 0) (hQ1 : carry (Q U L) L = 1)
    (hB0 : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hC0 : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hA0 : A 0 ≤ 9) (hBase : base = 3 ∨ base = 5) (hMatch : Matched A V i base)
    (hPi : P i = 11) (hRun : RunFrame U L i) (hOne : U (i + 1) = 1) :
    i + 2 < V ∧ P (i + 1) = 9 ∧ Matched A V (i + 1) (9 - base) ∧
    StateFrame U L (i + 1) 1 4 9 1 1 0 1 0 1 ∧
    ((U (i + 2) = 9 ∧ P (i + 2) = 9 ∧ Matched A V (i + 2) base ∧ Q U L (i + 2) = 16) ∨
     (base = 5 ∧ U (i + 2) = 13 ∧ P (i + 2) = 3 ∧ A (i + 2) = 9 ∧
       carry A (V - (i + 1)) = 1 ∧ carry A (V - (i + 2)) = 0 ∧
       carry A (V - (i + 3)) = 0 ∧ carry A (i + 3) = 1 ∧
       StateFrame U L (i + 2) 13 7 14 0 0 0 1 0 1) ∨
     (base = 5 ∧ U (i + 2) = 14 ∧ P (i + 2) = 4 ∧ Matched A V (i + 2) 0)) := by
  have firstRoom := matched_terminal_room A V i base hi hA0 hGrowA hMatch
  have ports := same_phase_eleven_ports A P U V W i base hA hP hWV firstRoom
    hGrowA hGrowP hAP hPU hBase hMatch.1 hMatch.2 hPi
  obtain ⟨_, balance, matched, _, _⟩ := ports.2.1 hOne
  have nextMatch : Matched A V (i + 1) (9 - base) := ⟨by omega, matched⟩
  have secondRoom := matched_terminal_room A V (i + 1) (9 - base) firstRoom hA0 hGrowA nextMatch
  have room : i + 2 < V := by simpa only [Nat.add_assoc] using secondRoom
  exact ⟨room, same_eleven_one_successor A P U V W L i base hA hP hU hT hR hQ hB
    hWV hLW room hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hBase hMatch hPi hRun hOne⟩

theorem same_u26_nine_u28_one_complete_successor
    (A P U : Nat → Nat) (V W L : Nat)
    (hA : Admissible V A) (hP : Admissible W P)
    (hU : Admissible L U) (hT : Admissible L (T U L))
    (hR : Admissible L (R U L)) (hQ : Admissible L (Q U L))
    (hB : Admissible (L + 1) (nextColumns (Q U L) L))
    (hV : 26 ≤ V) (hWV : W = V + 1) (hLW : L = W + 1)
    (hGrowA : carry A V = 1) (hGrowP : carry P W = 1)
    (hAP : ∀ i, i < V + 1 → nextColumns A V i = P i)
    (hPU : ∀ i, i < W + 1 → nextColumns P W i = U i)
    (hA0 : A 0 = 9) (hA24 : A 24 = 1 + 9 * carry A (V - 24))
    (hAl25 : carry A 25 = carry A (V - 24))
    (hP25 : P 25 = 2 ∨ P 25 = 11) (hPl25 : carry P 25 = 0)
    (hcU : carry U L = 0) (hcT : carry (T U L) L = 0)
    (hcR : carry (R U L) L = 0) (hcQ : carry (Q U L) L = 1)
    (hcB : carry (nextColumns (Q U L) L) (L + 1) = 0)
    (hcC : carry (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) = 0)
    (hsmall : ∀ j, j < L + 1 →
      nextColumns (nextColumns (nextColumns (Q U L) L) (L + 1)) (L + 1) j ≤ 9)
    (hQ20 : Q U L 20 = 12) (hQ21 : Q U L 21 = 10) (hQ22 : Q U L 22 = 17)
    (hQ23 : Q U L 23 = 1) (hQ24 : Q U L 24 = 9) (hQ25 : Q U L 25 = 9)
    (hU24 : U 24 = 17) (hT24 : T U L 24 = 14)
    (hR23 : R U L 23 = 0) (hR24 : R U L 24 = 9)
    (hU25 : U 25 = 9) (hT25 : T U L 25 = 9) (hR25 : R U L 25 = 9)
    (hUh26 : carry U (L - 26) = 0)
    (hTh26 : carry (T U L) (L - 26) = 0)
    (hRh26 : carry (R U L) (L - 26) = 1) (hU26 : U 26 = 9) (hOne : U 28 = 1) :
    30 ≤ V ∧ 32 ≤ L ∧ P 28 = 9 ∧ carry A 29 = carry A (V - 28) ∧
    StateFrame U L 28 1 4 9 1 1 0 1 0 1 ∧
    ((P 25 = 2 ∧ A 28 = 4 + 9 * carry A (V - 28)) ∨
     (P 25 = 11 ∧ A 28 = 6 + 9 * carry A (V - 28))) ∧
    ((U 29 = 9 ∧ P 29 = 9 ∧ Q U L 29 = 16 ∧ carry A 30 = carry A (V - 29) ∧
       ((P 25 = 2 ∧ A 29 = 5 + 9 * carry A (V - 29)) ∨
        (P 25 = 11 ∧ A 29 = 3 + 9 * carry A (V - 29)))) ∨
     (P 25 = 2 ∧ U 29 = 13 ∧ P 29 = 3 ∧ A 29 = 9 ∧
       carry A (V - 28) = 1 ∧ carry A (V - 29) = 0 ∧ carry A (V - 30) = 0 ∧
       carry A 30 = 1 ∧ StateFrame U L 29 13 7 14 0 0 0 1 0 1) ∨
     (P 25 = 2 ∧ U 29 = 14 ∧ P 29 = 4 ∧ Matched A V 29 0)) := by
  obtain ⟨v29, l31, p27, _, al28, run27, cases⟩ :=
    same_u26_nine_enters_uniform_phase A P U V W L hA hP hU hT hR hQ hB hV hWV hLW hGrowA hGrowP hAP hPU hA0 hA24 hAl25 hP25 hPl25 hcU hcT hcR hcQ hcB hcC hsmall hQ20 hQ21 hQ22 hQ23 hQ24 hQ25 hU24 hT24 hR23 hR24 hU25 hT25 hR25 hUh26 hTh26 hRh26 hU26
  have a0 : A 0 ≤ 9 := by omega
  rcases cases with ⟨p25two, a5⟩ | ⟨p25eleven, a3⟩
  · have match27 : Matched A V 27 5 := ⟨a5, al28⟩
    obtain ⟨room, p28, match28, state28, ports⟩ := same_eleven_one_successor_with_boundary
      A P U V W L 27 5 hA hP hU hT hR hQ hB hWV hLW (by omega)
      hGrowA hGrowP hAP hPU hcU hcT hcR hcQ hcB hcC hsmall a0 (Or.inr rfl) match27 p27 run27 hOne
    refine ⟨by omega, by omega, p28, match28.2, state28, Or.inl ⟨p25two, match28.1⟩, ?_⟩
    rcases ports with normal | lower | zero
    · obtain ⟨u9, p9, match29, q16⟩ := normal
      exact Or.inl ⟨u9, p9, q16, match29.2, Or.inl ⟨p25two, match29.1⟩⟩
    · obtain ⟨_, u13, p3, a9, alpha1, beta0, delta0, low1, state29⟩ := lower
      exact Or.inr (Or.inl ⟨p25two, u13, p3, a9, alpha1, beta0, delta0, low1, state29⟩)
    · obtain ⟨_, u14, p4, match29⟩ := zero
      exact Or.inr (Or.inr ⟨p25two, u14, p4, match29⟩)
  · have match27 : Matched A V 27 3 := ⟨a3, al28⟩
    obtain ⟨room, p28, match28, state28, ports⟩ := same_eleven_one_successor_with_boundary
      A P U V W L 27 3 hA hP hU hT hR hQ hB hWV hLW (by omega)
      hGrowA hGrowP hAP hPU hcU hcT hcR hcQ hcB hcC hsmall a0 (Or.inl rfl) match27 p27 run27 hOne
    refine ⟨by omega, by omega, p28, match28.2, state28, Or.inr ⟨p25eleven, match28.1⟩, ?_⟩
    rcases ports with normal | lower | zero
    · obtain ⟨u9, p9, match29, q16⟩ := normal
      exact Or.inl ⟨u9, p9, q16, match29.2, Or.inr ⟨p25eleven, match29.1⟩⟩
    · have impossible := lower.1
      omega
    · have impossible := zero.1
      omega

#print axioms matched_terminal_room
#print axioms same_eleven_one_successor_with_boundary
#print axioms same_u26_nine_u28_one_complete_successor
end P196.Research.UniformOneBoundary
