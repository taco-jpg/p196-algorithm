import SeventeenNineBaseBound

namespace P196.Research.ZeroNineSeventeenExit
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineFourTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.UniformOneBoundary
open P196.Research.ZeroLowNinePhase P196.Research.SeventeenNineBaseBound
open P196.Research.ActualAncestorPhaseClosure
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

theorem same_zero_low_nine_seventeen_exit_ports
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
    (hA0 : A 0 ≤ 9) (hPi : P i = 7) (hBase : base ≤ 9)
    (hMatch : Matched A V i base) (hRun : StateFrame U L i 9 9 9 0 0 0 1 1 1) :
    U (i + 1) = 17 →
    base ≤ 3 ∧ P (i + 1) = 9 ∧ carry P (i + 1) = 0 ∧ carry P (W - (i + 1)) = 1 ∧
    Matched A V (i + 1) (9 - base) ∧ StateFrame U L (i + 1) 17 14 9 0 0 0 0 1 1 ∧
    SeventeenNextRows (U (i + 2)) (T U L (i + 2)) (R U L (i + 2)) (Q U L (i + 2))
      (carry U (L - (i + 3))) (carry (T U L) (L - (i + 3))) (carry (R U L) (L - (i + 3))) ∧
    P (i + 2) = U (i + 2) + 10 ∧ carry P (i + 2) = 0 ∧
    (Q U L (i + 2) ≠ 9 →
      base ≤ 1 ∧ U (i + 2) = 8 ∧ P (i + 2) = 18 ∧
      ((base = 0 ∧ Matched A V (i + 2) 9) ∨
       (base = 1 ∧ UpperMismatch A V (i + 2)))) := by
  have room := matched_terminal_room A V i base hi hA0 hGrowA hMatch
  have next := same_zero_low_nine_four_predecessor_phase P U W L i hP hU hT hR hQ hB hLW
    (by omega) hGrowP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall (Or.inr (Or.inl hPi)) hRun
  intro u17
  have pNine : P (i + 1) = 9 ∧ carry P (W - (i + 1)) = 1 := by
    rcases next.2.1 with h9 | h9 | h14 | h17
    · omega
    · omega
    · omega
    · exact ⟨h17.2.2.1,h17.2.2.2⟩
  have plNext : carry P (i + 1) = 0 := next.2.2.1 (Or.inr hPi)
  have state : StateFrame U L (i + 1) 17 14 9 0 0 0 0 1 1 := by
    rcases next.2.2.2.2 with h9 | h14 | h17
    · have u9 := h9.1; omega
    · have u14 := h14.1; omega
    · exact h17
  have step := same_matched_ancestor_phase_step A P V i base hA room hGrowA hAP hBase hMatch
  have normal : ∃ nextBase, nextBase ≤ 9 ∧ Matched A V (i + 1) nextBase ∧ base + nextBase = 9 := by
    rcases step.2 with ⟨nextBase,bound,matched,sum⟩ | ⟨_lower,sum⟩ | ⟨_upper,sum⟩
    · exact ⟨nextBase,bound,matched,by omega⟩
    · omega
    · omega
  obtain ⟨nextBase,bound,matched,sum⟩ := normal
  have future := same_seventeen_nine_requires_large_matched_base A P U V W L (i + 1) nextBase
    hA hP hU hT hR hQ hB hWV hLW room hGrowA hGrowP hAP hPU
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hA0 pNine.1 plNext pNine.2 bound matched state
  obtain ⟨nextRows,lowAfter,shift,_p16,required,_phase,ninePort⟩ := future
  have eqBase : nextBase = 9 - base := by omega
  have matchedNext : Matched A V (i + 1) (9 - base) := by rw [eqBase] at matched; exact matched
  have rows : SeventeenNextRows (U (i + 2)) (T U L (i + 2)) (R U L (i + 2)) (Q U L (i + 2))
      (carry U (L - (i + 3))) (carry (T U L) (L - (i + 3))) (carry (R U L) (L - (i + 3))) := by
    simpa only [Nat.add_assoc] using nextRows.1
  have shiftAfter : P (i + 2) = U (i + 2) + 10 := by simpa only [Nat.add_assoc] using shift
  have lowAfter' : carry P (i + 2) = 0 := by simpa only [Nat.add_assoc] using lowAfter
  refine ⟨by omega,pNine.1,plNext,pNine.2,matchedNext,state,rows,shiftAfter,lowAfter',?_⟩
  intro exit
  have u8 : U (i + 2) = 8 := by
    rcases rows with h | h | h | h | h <;> omega
  have p18 : P (i + 2) = 18 := by omega
  have roomAfter := matched_terminal_room A V (i + 1) nextBase room hA0 hGrowA matched
  have stepAfter := same_matched_ancestor_phase_step A P V (i + 1) nextBase hA roomAfter
    hGrowA hAP bound matched
  simp only [Nat.add_assoc] at stepAfter
  have afterUpper : P (i + 2) ≤ nextBase + 10 := by
    rcases stepAfter.2 with ⟨lastBase,lastBound,_matched,lastSum⟩ | ⟨_lower,lastSum⟩ | ⟨_upper,lastSum⟩
    · change P (i + 2) = nextBase + lastBase at lastSum
      omega
    · change P (i + 2) + 1 = nextBase at lastSum
      omega
    · change P (i + 2) = nextBase + 10 at lastSum
      omega
  have baseSmall : base ≤ 1 := by omega
  refine ⟨baseSmall,u8,p18,?_⟩
  by_cases b0 : base = 0
  · have nb9 : nextBase = 9 := by omega
    have finalMatch : Matched A V (i + 2) (U (i + 2) + 1) := by
      simpa only [Nat.add_assoc] using ninePort nb9
    rw [u8] at finalMatch
    exact Or.inl ⟨b0,finalMatch⟩
  · have b1 : base = 1 := by omega
    have nb8 : nextBase = 8 := by omega
    rcases stepAfter.2 with ⟨lastBase,lastBound,_matched,lastSum⟩ | ⟨_lower,lastSum⟩ | ⟨upper,_lastSum⟩
    · change P (i + 2) = nextBase + lastBase at lastSum
      omega
    · change P (i + 2) + 1 = nextBase at lastSum
      omega
    · exact Or.inr ⟨b1,by simpa only [Nat.add_assoc] using upper⟩

#print axioms same_zero_low_nine_seventeen_exit_ports
end P196.Research.ZeroNineSeventeenExit
