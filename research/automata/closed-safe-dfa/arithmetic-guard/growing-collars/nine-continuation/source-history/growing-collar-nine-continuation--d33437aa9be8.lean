import P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer

/-!
Exact h=5, a=9 continuation with the literal empty-stock boundary.
The generic eighteen-stock transport is imported unchanged.
Source-only: no source or certificate evaluation has occurred.
The finite cap transitions do not assert a repeated cycle.
-/
namespace P196.OriginalArithmeticGuard.GrowingCollarNineContinuation

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.GrowingCollarFamily
open P196.OriginalArithmeticGuard.GrowingCollarThirdStep
open P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer
open P196.OriginalForwardImage

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def thirdWord (n : Nat) : Agent107.FoldedTransducer.Word :=
  afterNearFullWord 9 5 5 n

def fourthWord (n : Nat) : Agent107.FoldedTransducer.Word :=
  stockWord [10, 8] [11, 4] (some 4) n

def fifthWord (n : Nat) : Agent107.FoldedTransducer.Word :=
  stockWord [1, 9, 17] [11, 6, 8] none n

def fifthZero : Agent107.FoldedTransducer.Word :=
  ⟨[1, 9, 10, 6, 8], none⟩

def sixthWord (n : Nat) : Agent107.FoldedTransducer.Word :=
  stockWord [3, 9, 15] [3, 13, 16] none n

def seventhWord (n : Nat) : Agent107.FoldedTransducer.Word :=
  stockWord [7, 9, 11] [17, 8, 7, 14] none n

private def growing (low high : Nat) (delay : Int) : State :=
  ⟨1, low, high, delay, true⟩

private def flat (low high : Nat) : State :=
  ⟨0, low, high, -1, true⟩

private theorem path_cons_eq {s t u : State} {q y : Nat}
    {xs ys : List Nat}
    (he : Transition s q t) (hy : emit s q t.high = y)
    (ht : PairPath t xs ys u) :
    PairPath s (q :: xs) (y :: ys) u := by
  rw [← hy]
  exact PairPath.cons he ht

private theorem ready_next {w : Agent107.FoldedTransducer.Word}
    (hr : Ready w) : Ready (stepWord w) := by
  exact ready_foldPrefix
    (NormalizationBridge.admissible_next (columns w) (width w)
      (ready_admissible hr))

/-- The proposed fourth image is literal for every stock, including zero. -/
theorem fourth_ready_step (n : Nat) :
    Ready (thirdWord n) ∧ stepWord (thirdWord n) = fourthWord n := by
  have hp : PairPath (initial 1) ([9, 18] ++ List.replicate 0 18)
      [10, 8] (stockState 1) := by
    exact path_cons_eq (t := growing 0 1 0) (by decide) (by decide)
      (path_cons_eq (t := stockState 1) (by decide) (by decide)
        (PairPath.nil _))
  have hq : PairPath (stockState 1) [11, 2] [11, 4]
      (growing 0 0 2) := by
    exact path_cons_eq (t := growing 1 0 1) (by decide) (by decide)
      (path_cons_eq (t := growing 0 0 2) (by decide) (by decide)
        (PairPath.nil _))
  have hs := stock_transfer 1 0 n (by decide)
    [9, 18] [11, 2] [10, 8] [11, 4] none (growing 0 0 2)
    hp hq (by decide)
  simpa [thirdWord, afterNearFullWord, lateCap, fourthWord, stockWord,
    terminalExtra, terminalCenter, growing] using hs

/-- The fourth edge has the original physical overflow one. -/
theorem fourth_growth (n : Nat) :
    carry (columns (thirdWord n)) (width (thirdWord n)) = 1 := by
  have hr := (fourth_ready_step n).1
  have ha := ready_admissible hr
  have hw : width (thirdWord n) = 2 * n + 8 := by
    simpa only [thirdWord] using afterNearFull_width 9 5 5 n
  have h0 : columns (thirdWord n) 0 = 9 := by rfl
  have h1 : columns (thirdWord n) 1 = 18 := by rfl
  have hs0 := ha.2.2.2.1 0 ha.1
  rw [h0, Nat.sub_zero] at hs0
  have hs1 := ha.2.2.2.1 1 (by omega)
  have hi : width (thirdWord n) - 1 - 1 = width (thirdWord n) - 2 := by omega
  rw [h1, hi] at hs1
  have e1 := column_equation (columns (thirdWord n)) (width (thirdWord n) - 2)
  have hidx1 : width (thirdWord n) - 2 + 1 = width (thirdWord n) - 1 := by omega
  rw [hidx1, ← hs1] at e1
  have o1 := output_bounded (columns (thirdWord n)) (width (thirdWord n) - 2)
  have b1 := carry_bounded (columns (thirdWord n)) (width (thirdWord n))
    ha.2.2.1 (width (thirdWord n) - 1) (by omega)
  have hc1 : carry (columns (thirdWord n)) (width (thirdWord n) - 1) = 1 := by
    omega
  have e0 := column_equation (columns (thirdWord n)) (width (thirdWord n) - 1)
  have hidx0 : width (thirdWord n) - 1 + 1 = width (thirdWord n) := by omega
  rw [hidx0, ← hs0, hc1] at e0
  have o0 := output_bounded (columns (thirdWord n)) (width (thirdWord n) - 1)
  have b0 := carry_bounded (columns (thirdWord n)) (width (thirdWord n))
    ha.2.2.1 (width (thirdWord n)) (Nat.le_refl _)
  omega

/-- One eighteen is consumed by the incoming fifth-edge cap. -/
theorem fifth_positive_ready_step (n : Nat) :
    Ready (fourthWord (n + 1)) ∧
      stepWord (fourthWord (n + 1)) = fifthWord n := by
  have hp : PairPath (initial 1) ([10, 8] ++ List.replicate 1 18)
      [1, 9, 17] (stockState 1) := by
    exact path_cons_eq (t := growing 1 0 0) (by decide) (by decide)
      (path_cons_eq (t := growing 0 1 9) (by decide) (by decide)
        (path_cons_eq (t := stockState 1) (by decide) (by decide)
          (PairPath.nil _)))
  have hq : PairPath (stockState 1) [11, 4] [11, 6]
      (growing 0 0 4) := by
    exact path_cons_eq (t := growing 1 0 1) (by decide) (by decide)
      (path_cons_eq (t := growing 0 0 4) (by decide) (by decide)
        (PairPath.nil _))
  have hs := stock_transfer 1 1 n (by decide)
    [10, 8] [11, 4] [1, 9, 17] [11, 6] (some 4) (growing 0 0 4)
    hp hq (by decide)
  have hn : 1 + n = n + 1 := by omega
  rw [hn] at hs
  simpa [fourthWord, fifthWord, stockWord, terminalExtra, terminalCenter,
    growing, List.append_assoc] using hs

/-- Empty stock follows its own path; no truncated subtraction is used. -/
theorem fifth_zero_ready_step :
    Ready (fourthWord 0) ∧ stepWord (fourthWord 0) = fifthZero := by
  have hp : PairPath (initial 1) [10, 8, 11, 4] [1, 9, 10, 6]
      (growing 0 0 4) := by
    exact path_cons_eq (t := growing 1 0 0) (by decide) (by decide)
      (path_cons_eq (t := growing 0 1 9) (by decide) (by decide)
        (path_cons_eq (t := growing 1 0 1) (by decide) (by decide)
          (path_cons_eq (t := growing 0 0 4) (by decide) (by decide)
            (PairPath.nil _))))
  have hs := pairPath_semantics 1 (by decide) _ _ _ (some 4) hp (by decide)
  simpa [fourthWord, fifthZero, stockWord, terminalExtra, terminalCenter,
    growing] using hs

/-- The positive-stock formula cannot extend to zero by replacing n-1 with zero. -/
theorem fifth_zero_not_positive_formula :
    stepWord (fourthWord 0) ≠ fifthWord 0 := by
  rw [fifth_zero_ready_step.2]
  intro he
  have hl := congrArg (fun w : Agent107.FoldedTransducer.Word => w.pairs.length) he
  change (5 : Nat) = 6 at hl
  omega

/-- This next flat cap transformation preserves the remaining eighteen stock. -/
theorem sixth_ready_step (n : Nat) :
    Ready (fifthWord n) ∧ stepWord (fifthWord n) = sixthWord n := by
  have hp : PairPath (initial 0) ([1, 9, 17] ++ List.replicate 0 18)
      [3, 9, 15] (stockState 0) := by
    exact path_cons_eq (t := flat 0 1) (by decide) (by decide)
      (path_cons_eq (t := flat 0 1) (by decide) (by decide)
        (path_cons_eq (t := stockState 0) (by decide) (by decide)
          (PairPath.nil _)))
  have hq : PairPath (stockState 0) [11, 6, 8] [3, 13, 16] (flat 0 0) := by
    exact path_cons_eq (t := flat 1 0) (by decide) (by decide)
      (path_cons_eq (t := flat 0 0) (by decide) (by decide)
        (path_cons_eq (t := flat 0 0) (by decide) (by decide)
          (PairPath.nil _)))
  have hs := stock_transfer 0 0 n (by decide)
    [1, 9, 17] [11, 6, 8] [3, 9, 15] [3, 13, 16]
    none (flat 0 0) hp hq (by decide)
  simpa [fifthWord, sixthWord, stockWord, terminalExtra, terminalCenter, flat] using hs

/-- One final eighteen belongs to the actual outgoing seventh-edge cap. -/
theorem seventh_positive_ready_step (n : Nat) :
    Ready (sixthWord (n + 1)) ∧
      stepWord (sixthWord (n + 1)) = seventhWord n := by
  have hp : PairPath (initial 0) ([3, 9, 15] ++ List.replicate 0 18)
      [7, 9, 11] (stockState 0) := by
    exact path_cons_eq (t := flat 0 1) (by decide) (by decide)
      (path_cons_eq (t := flat 0 1) (by decide) (by decide)
        (path_cons_eq (t := stockState 0) (by decide) (by decide)
          (PairPath.nil _)))
  have hq : PairPath (stockState 0) [18, 3, 13, 16]
      [17, 8, 7, 14] (stockState 0) := by
    exact path_cons_eq (t := flat 1 0) (by decide) (by decide)
      (path_cons_eq (t := flat 0 1) (by decide) (by decide)
        (path_cons_eq (t := stockState 0) (by decide) (by decide)
          (path_cons_eq (t := stockState 0) (by decide) (by decide)
            (PairPath.nil _))))
  have hs := stock_transfer 0 0 n (by decide)
    [3, 9, 15] [18, 3, 13, 16] [7, 9, 11] [17, 8, 7, 14]
    none (stockState 0) hp hq (by decide)
  simpa [sixthWord, seventhWord, stockWord, terminalExtra, terminalCenter,
    stockState, ← List.replicate_append_replicate, List.append_assoc] using hs

/-- Four concrete edges consume exactly two stock cells.
The target is a new cap state, not an asserted return to the input cap. -/
theorem four_edge_transition (n : Nat) :
    stepWord (stepWord (stepWord (stepWord (thirdWord (n + 2))))) =
      seventhWord n := by
  rw [(fourth_ready_step (n + 2)).2]
  have hf := (fifth_positive_ready_step (n + 1)).2
  have hn : n + 1 + 1 = n + 2 := by omega
  rw [hn] at hf
  rw [hf, (sixth_ready_step (n + 1)).2, (seventh_positive_ready_step n).2]

/-- The outgoing cap cannot simply be iterated as the same input cap. -/
theorem seventh_ne_third (n m : Nat) :
    seventhWord n ≠ thirdWord m := by
  intro he
  have hh := congrArg (fun w : Agent107.FoldedTransducer.Word => columns w 0) he
  change 7 = 9 at hh
  omega

/-- The canonical fourth image retains Ready and the original arithmetic guard. -/
theorem canonical_fourth (k : Nat) :
    stepWord (stepWord (stepWord (stepWord (sourceWord 9 5 k)))) =
      fourthWord (2 * k) ∧
    Ready (fourthWord (2 * k)) ∧ G (fourthWord (2 * k)) := by
  have h3 := upper_three_steps 9 5 k (Or.inl rfl) (by decide) (by decide)
  have he3 : stepWord (stepWord (stepWord (sourceWord 9 5 k))) =
      thirdWord (2 * k) := by
    simpa [thirdWord] using h3.2.2.1
  have h4 := fourth_ready_step (2 * k)
  have hg3 : G (thirdWord (2 * k)) := by
    simpa [thirdWord] using h3.2.2.2.2.2.1
  have hr4 := ready_next h4.1
  have hg4 := G_stepWord _ h4.1 hg3
  rw [h4.2] at hr4 hg4
  exact ⟨by rw [he3, h4.2], hr4, hg4⟩

/-- Positive canonical stock k+1 reaches the exact seventh cap with stock 2*k. -/
theorem canonical_seventh (k : Nat) :
    stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (sourceWord 9 5 (k + 1)))))))) =
      seventhWord (2 * k) := by
  have h3 := upper_three_steps 9 5 (k + 1) (Or.inl rfl) (by decide) (by decide)
  have he3 : stepWord (stepWord (stepWord (sourceWord 9 5 (k + 1)))) =
      thirdWord (2 * k + 2) := by
    simpa [thirdWord, Nat.mul_add] using h3.2.2.1
  rw [he3]
  exact four_edge_transition (2 * k)

/-- The same four edges preserve the original arithmetic guard. -/
theorem four_edge_ready_guard (n : Nat) (hg : G (thirdWord (n + 2))) :
    Ready (seventhWord n) ∧ G (seventhWord n) := by
  have h4 := fourth_ready_step (n + 2)
  have h5 := fifth_positive_ready_step (n + 1)
  have hn : n + 1 + 1 = n + 2 := by omega
  rw [hn] at h5
  have h6 := sixth_ready_step (n + 1)
  have h7 := seventh_positive_ready_step n
  have g4 := G_stepWord _ h4.1 hg
  rw [h4.2] at g4
  have g5 := G_stepWord _ h5.1 g4
  rw [h5.2] at g5
  have g6 := G_stepWord _ h6.1 g5
  rw [h6.2] at g6
  have g7 := G_stepWord _ h7.1 g6
  have r7 := ready_next h7.1
  rw [h7.2] at g7 r7
  exact ⟨r7, g7⟩

/-- Acceptance is transported from the SAME original input word.
No acceptance of a replacement canonical predecessor is assumed. -/
theorem four_edge_accepted {N : Nat} (M : Agent107.FoldedDFA.DFA N)
    (hc : Closed M) (n : Nat) (ha : M.accepts (thirdWord (n + 2))) :
    M.accepts (seventhWord n) := by
  have h4 := fourth_ready_step (n + 2)
  have h5 := fifth_positive_ready_step (n + 1)
  have hn : n + 1 + 1 = n + 2 := by omega
  rw [hn] at h5
  have h6 := sixth_ready_step (n + 1)
  have h7 := seventh_positive_ready_step n
  have a4 := ready_step_accepted M hc h4.1 ha
  rw [h4.2] at a4
  have a5 := ready_step_accepted M hc h5.1 a4
  rw [h5.2] at a5
  have a6 := ready_step_accepted M hc h6.1 a5
  rw [h6.2] at a6
  have a7 := ready_step_accepted M hc h7.1 a6
  rwa [h7.2] at a7

#print axioms fourth_ready_step
#print axioms fourth_growth
#print axioms fifth_positive_ready_step
#print axioms fifth_zero_ready_step
#print axioms fifth_zero_not_positive_formula
#print axioms sixth_ready_step
#print axioms seventh_positive_ready_step
#print axioms four_edge_transition
#print axioms seventh_ne_third
#print axioms canonical_fourth
#print axioms canonical_seventh
#print axioms four_edge_ready_guard
#print axioms four_edge_accepted

end P196.OriginalArithmeticGuard.GrowingCollarNineContinuation
