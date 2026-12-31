import P196.OriginalArithmeticGuard.GrowingCollarNineContinuation

/-!
The next exact a9 cap update after the accepted seventh cap.
Three original edges consume one eighteen from positive stock.
Zero stock follows its own literal path; no truncated subtraction is used.
All previous cap edges and the generic eighteen transfer are imported.
This module asserts no recurrence, actual entry, or cofinal reserve.
-/
namespace P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.GrowingCollarFamily
open P196.OriginalArithmeticGuard.GrowingCollarEighteenTransfer
open P196.OriginalArithmeticGuard.GrowingCollarNineContinuation
open P196.OriginalForwardImage

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def eighthWord (n : Nat) : Agent107.FoldedTransducer.Word :=
  stockWord [15, 9, 3] [15, 17, 15, 9] none n

def ninthWord (n : Nat) : Agent107.FoldedTransducer.Word :=
  stockWord [6, 5, 13, 12] [15, 14, 14, 6] (some 0) n

def ninthZero : Agent107.FoldedTransducer.Word :=
  ⟨[6, 5, 13, 9, 14, 14, 6], some 0⟩

def tenthWord (n : Nat) : Agent107.FoldedTransducer.Word :=
  stockWord [12, 11, 7, 6] [12, 10, 9, 13] (some 0) n

def tenthZero : Agent107.FoldedTransducer.Word :=
  ⟨[12, 11, 7, 0, 10, 9, 13], some 0⟩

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

/-- The first new edge preserves all remaining stock, including zero. -/
theorem eighth_ready_step (n : Nat) :
    Ready (seventhWord n) ∧ stepWord (seventhWord n) = eighthWord n := by
  have hp : PairPath (initial 0) ([7, 9, 11] ++ List.replicate 0 18)
      [15, 9, 3] (stockState 0) := by
    exact path_cons_eq (t := flat 0 1) (by decide) (by decide)
      (path_cons_eq (t := flat 0 1) (by decide) (by decide)
        (path_cons_eq (t := stockState 0) (by decide) (by decide)
          (PairPath.nil _)))
  have hq : PairPath (stockState 0) [17, 8, 7, 14]
      [15, 17, 15, 9] (stockState 0) := by
    exact path_cons_eq (t := flat 1 0) (by decide) (by decide)
      (path_cons_eq (t := flat 0 0) (by decide) (by decide)
        (path_cons_eq (t := flat 0 1) (by decide) (by decide)
          (path_cons_eq (t := stockState 0) (by decide) (by decide)
            (PairPath.nil _))))
  have hs := stock_transfer 0 0 n (by decide)
    [7, 9, 11] [17, 8, 7, 14] [15, 9, 3] [15, 17, 15, 9]
    none (stockState 0) hp hq (by decide)
  simpa [seventhWord, eighthWord, stockWord, terminalExtra, terminalCenter,
    stockState] using hs

/-- The growing edge consumes exactly one incoming eighteen. -/
theorem ninth_positive_ready_step (n : Nat) :
    Ready (eighthWord (n + 1)) ∧
      stepWord (eighthWord (n + 1)) = ninthWord n := by
  have hp : PairPath (initial 1) ([15, 9, 3] ++ List.replicate 1 18)
      [6, 5, 13, 12] (stockState 1) := by
    exact path_cons_eq (t := growing 1 0 5) (by decide) (by decide)
      (path_cons_eq (t := growing 1 0 9) (by decide) (by decide)
        (path_cons_eq (t := growing 0 1 4) (by decide) (by decide)
          (path_cons_eq (t := stockState 1) (by decide) (by decide)
            (PairPath.nil _))))
  have hq : PairPath (stockState 1) [15, 17, 15, 9]
      [15, 14, 14, 6] (growing 1 1 0) := by
    exact path_cons_eq (t := growing 1 1 6) (by decide) (by decide)
      (path_cons_eq (t := growing 1 1 8) (by decide) (by decide)
        (path_cons_eq (t := growing 1 1 6) (by decide) (by decide)
          (path_cons_eq (t := growing 1 1 0) (by decide) (by decide)
            (PairPath.nil _))))
  have hs := stock_transfer 1 1 n (by decide)
    [15, 9, 3] [15, 17, 15, 9] [6, 5, 13, 12] [15, 14, 14, 6]
    none (growing 1 1 0) hp hq (by decide)
  have hn : 1 + n = n + 1 := by omega
  rw [hn] at hs
  simpa [eighthWord, ninthWord, stockWord, terminalExtra, terminalCenter,
    growing] using hs

/-- Empty stock reaches a shorter ninth cap through its actual path. -/
theorem ninth_zero_ready_step :
    Ready (eighthWord 0) ∧ stepWord (eighthWord 0) = ninthZero := by
  have hp : PairPath (initial 1) [15, 9, 3, 15, 17, 15, 9]
      [6, 5, 13, 9, 14, 14, 6] (growing 1 1 0) := by
    exact path_cons_eq (t := growing 1 0 5) (by decide) (by decide)
      (path_cons_eq (t := growing 1 0 9) (by decide) (by decide)
        (path_cons_eq (t := growing 0 1 4) (by decide) (by decide)
          (path_cons_eq (t := growing 1 1 6) (by decide) (by decide)
            (path_cons_eq (t := growing 1 1 8) (by decide) (by decide)
              (path_cons_eq (t := growing 1 1 6) (by decide) (by decide)
                (path_cons_eq (t := growing 1 1 0) (by decide) (by decide)
                  (PairPath.nil _)))))))
  have hs := pairPath_semantics 1 (by decide) _ _ _ none hp (by decide)
  simpa [eighthWord, ninthZero, stockWord, terminalExtra, terminalCenter,
    growing] using hs

/-- The next flat edge preserves the residual stock. -/
theorem tenth_ready_step (n : Nat) :
    Ready (ninthWord n) ∧ stepWord (ninthWord n) = tenthWord n := by
  have hp : PairPath (initial 0) ([6, 5, 13, 12] ++ List.replicate 0 18)
      [12, 11, 7, 6] (stockState 0) := by
    exact path_cons_eq (t := flat 0 0) (by decide) (by decide)
      (path_cons_eq (t := flat 0 1) (by decide) (by decide)
        (path_cons_eq (t := stockState 0) (by decide) (by decide)
          (path_cons_eq (t := stockState 0) (by decide) (by decide)
            (PairPath.nil _))))
  have hq : PairPath (stockState 0) [15, 14, 14, 6]
      [12, 10, 9, 13] (flat 0 0) := by
    exact path_cons_eq (t := stockState 0) (by decide) (by decide)
      (path_cons_eq (t := stockState 0) (by decide) (by decide)
        (path_cons_eq (t := flat 1 0) (by decide) (by decide)
          (path_cons_eq (t := flat 0 0) (by decide) (by decide)
            (PairPath.nil _))))
  have hs := stock_transfer 0 0 n (by decide)
    [6, 5, 13, 12] [15, 14, 14, 6] [12, 11, 7, 6] [12, 10, 9, 13]
    (some 0) (flat 0 0) hp hq (by decide)
  simpa [ninthWord, tenthWord, stockWord, terminalExtra, terminalCenter,
    flat] using hs

/-- The empty-stock exit also keeps its distinct tenth word. -/
theorem tenth_zero_ready_step :
    Ready ninthZero ∧ stepWord ninthZero = tenthZero := by
  have hp : PairPath (initial 0) [6, 5, 13, 9, 14, 14, 6]
      [12, 11, 7, 0, 10, 9, 13] (flat 0 0) := by
    exact path_cons_eq (t := flat 0 0) (by decide) (by decide)
      (path_cons_eq (t := flat 0 1) (by decide) (by decide)
        (path_cons_eq (t := stockState 0) (by decide) (by decide)
          (path_cons_eq (t := stockState 0) (by decide) (by decide)
            (path_cons_eq (t := stockState 0) (by decide) (by decide)
              (path_cons_eq (t := flat 1 0) (by decide) (by decide)
                (path_cons_eq (t := flat 0 0) (by decide) (by decide)
                  (PairPath.nil _)))))))
  have hs := pairPath_semantics 0 (by decide) _ _ _ (some 0) hp (by decide)
  simpa [ninthZero, tenthZero, terminalExtra, terminalCenter, flat] using hs

/-- The required reserve is one cell; the target has exactly the residual n. -/
theorem three_edge_positive (n : Nat) :
    stepWord (stepWord (stepWord (seventhWord (n + 1)))) = tenthWord n := by
  rw [(eighth_ready_step (n + 1)).2, (ninth_positive_ready_step n).2,
    (tenth_ready_step n).2]

theorem three_edge_zero :
    stepWord (stepWord (stepWord (seventhWord 0))) = tenthZero := by
  rw [(eighth_ready_step 0).2, ninth_zero_ready_step.2, tenth_zero_ready_step.2]

/-- Truncated subtraction cannot turn the zero exit into the positive rule. -/
theorem zero_exit_ne_positive :
    stepWord (stepWord (stepWord (seventhWord 0))) ≠ tenthWord 0 := by
  rw [three_edge_zero]
  intro he
  have hl := congrArg (fun w : Agent107.FoldedTransducer.Word => w.pairs.length) he
  change (7 : Nat) = 8 at hl
  omega

/-- The new target is not a return to the old seventh cap at any stock. -/
theorem tenth_ne_seventh (n m : Nat) :
    tenthWord n ≠ seventhWord m := by
  intro he
  have hh := congrArg (fun w : Agent107.FoldedTransducer.Word => columns w 0) he
  change (12 : Nat) = 7 at hh
  omega

theorem three_edge_ready_guard (n : Nat) (hg : G (seventhWord (n + 1))) :
    Ready (tenthWord n) ∧ G (tenthWord n) := by
  have h8 := eighth_ready_step (n + 1)
  have h9 := ninth_positive_ready_step n
  have h10 := tenth_ready_step n
  have g8 := G_stepWord _ h8.1 hg
  rw [h8.2] at g8
  have g9 := G_stepWord _ h9.1 g8
  rw [h9.2] at g9
  have g10 := G_stepWord _ h10.1 g9
  have r10 := ready_next h10.1
  rw [h10.2] at g10 r10
  exact ⟨r10, g10⟩

/-- All three edges stay in the SAME original Closed language. -/
theorem three_edge_accepted {N : Nat} (M : Agent107.FoldedDFA.DFA N)
    (hc : Closed M) (n : Nat) (ha : M.accepts (seventhWord (n + 1))) :
    M.accepts (tenthWord n) := by
  have h8 := eighth_ready_step (n + 1)
  have h9 := ninth_positive_ready_step n
  have h10 := tenth_ready_step n
  have a8 := ready_step_accepted M hc h8.1 ha
  rw [h8.2] at a8
  have a9 := ready_step_accepted M hc h9.1 a8
  rw [h9.2] at a9
  have a10 := ready_step_accepted M hc h10.1 a9
  rwa [h10.2] at a10

theorem three_edge_zero_accepted {N : Nat} (M : Agent107.FoldedDFA.DFA N)
    (hc : Closed M) (ha : M.accepts (seventhWord 0)) :
    M.accepts tenthZero := by
  have h8 := eighth_ready_step 0
  have a8 := ready_step_accepted M hc h8.1 ha
  rw [h8.2] at a8
  have a9 := ready_step_accepted M hc ninth_zero_ready_step.1 a8
  rw [ninth_zero_ready_step.2] at a9
  have a10 := ready_step_accepted M hc tenth_zero_ready_step.1 a9
  rwa [tenth_zero_ready_step.2] at a10

/-- This composes the already accepted seven-edge theorem without rebuilding it. -/
theorem canonical_tenth_positive (k : Nat) :
    stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (sourceWord 9 5 (k + 2))))))))))) = tenthWord (2 * k + 1) := by
  have h7 := canonical_seventh (k + 1)
  have hk : k + 1 + 1 = k + 2 := by omega
  rw [hk] at h7
  rw [h7]
  have hn : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  rw [hn]
  exact three_edge_positive (2 * k + 1)

theorem canonical_tenth_zero :
    stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (sourceWord 9 5 1)))))))))) = tenthZero := by
  have h7 := canonical_seventh 0
  have he : stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (stepWord (sourceWord 9 5 1))))))) = seventhWord 0 := by
    simpa using h7
  rw [he]
  exact three_edge_zero

#print axioms eighth_ready_step
#print axioms ninth_positive_ready_step
#print axioms ninth_zero_ready_step
#print axioms tenth_ready_step
#print axioms tenth_zero_ready_step
#print axioms three_edge_positive
#print axioms three_edge_zero
#print axioms zero_exit_ne_positive
#print axioms tenth_ne_seventh
#print axioms three_edge_ready_guard
#print axioms three_edge_accepted
#print axioms three_edge_zero_accepted
#print axioms canonical_tenth_positive
#print axioms canonical_tenth_zero

end P196.OriginalArithmeticGuard.GrowingCollarNineStockUpdate
