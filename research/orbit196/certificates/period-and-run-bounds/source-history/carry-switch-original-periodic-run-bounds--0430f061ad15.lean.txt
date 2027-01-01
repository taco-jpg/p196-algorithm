import P196.CarrySwitchOriginalSingleStockCertificate

/-! Periodic supplied tails have bounded maximal-run count and unbounded
maximal-run lengths in the original half-row. All rows retain the supplied n.
The public supplied tail, full-Candidate phase identity, and width-growth
theorems are reused. No coordinate is assumed to grow individually.
The private expanded-length identity is the same definition reduction used
in OriginalStockMass.actual_stock_length_decomposition.
SOURCE_ONLY_NATIVE_PENDING: no source, driver, or native invocation. -/
namespace N152CarrySeparation.CarrySwitchOriginalPeriodicRunBounds

open PaperThreeRun
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalRuns
open N152CarrySeparation.CarrySwitchOriginalPredecessor
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes CommonWindow)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockCycleReturns
  (cycleStockShift profile_cycle_phase)
open N152CarrySeparation.CarrySwitchOriginalProfileGrowth
  (profileGrowthCount common_window_period_drift profile_growth_count_period_mul)
open N152CarrySeparation.CarrySwitchOriginalSuppliedPeriodicTail
  (supplied_nondepleting_tail)
open N152CarrySeparation.CarrySwitchOriginalSingleStockCertificate
  (supplied_nondepleting_period_growth)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem actual_expanded_length (q : Nat → Nat) (L n : Nat) :
    (expand (actualRuns q L n)).length = halfWidth q L n := by
  unfold actualRuns
  rw [(reducedRuns_spec (halfWord (rows q L n) (fullWidth q L n))).2]
  simp only [halfWord, coefficientWord, List.length_ofFn, halfWidth]

private theorem expand_length_le (rs : List PaperThreeRun.Run) (M : Nat)
    (hBound : ∀ r ∈ rs, r.2 ≤ M) :
    (expand rs).length ≤ rs.length * M := by
  revert hBound
  induction rs with
  | nil =>
      intro hBound
      simpa only [expand, List.length_nil, Nat.zero_mul] using (Nat.le_refl 0)
  | cons r rs ih =>
      intro hBound
      have hHead : r.2 ≤ M := hBound r (by simp)
      have hRest : ∀ s ∈ rs, s.2 ≤ M :=
        fun s hs => hBound s (by simp [hs])
      have hTail := ih hRest
      rcases r with ⟨a,m⟩
      simp only [expand, List.length_append, List.length_replicate,
        List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

/-- The original maximal-run count is exactly the returned phase shape. -/
theorem supplied_nondepleting_run_count
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p : Nat) (hp : 0 < p)
    (hReturn : iterate profileSuccessor p c = c)
    (hNonnegative : ∀ i : Nat, 0 ≤ cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) :
    ∀ j : Nat,
      runCount (halfWord (rows q L (n+j)) (fullWidth q L (n+j))) =
        (iterate profileSuccessor (j%p) c).1.1.length := by
  intro j
  have hReal := (supplied_nondepleting_tail
    q L threshold ha c p hp hReturn hNonnegative n hStart).2.1 j
  have hRuns : (actualRuns q L (n+j)).length =
      (iterate profileSuccessor j c).1.1.length := by
    simpa only [List.length_map] using congrArg List.length hReal.1.2.1
  have hPhase : iterate profileSuccessor j c =
      iterate profileSuccessor (j%p) c := by
    have h := profile_cycle_phase c p hReturn (j%p) (j/p)
    rw [Nat.mod_add_div] at h
    exact h
  have hCount := runCount_expand
    (reducedRuns (halfWord (rows q L (n+j)) (fullWidth q L (n+j))))
    (reducedRuns_spec (halfWord (rows q L (n+j)) (fullWidth q L (n+j)))).1
  rw [(reducedRuns_spec
    (halfWord (rows q L (n+j)) (fullWidth q L (n+j)))).2] at hCount
  exact hCount.trans (hRuns.trans
    (congrArg (fun d : Candidate => d.1.1.length) hPhase))

/-- The finitely many full-Candidate phase shapes bound every future count. -/
theorem supplied_nondepleting_run_count_bounded
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p : Nat) (hp : 0 < p)
    (hReturn : iterate profileSuccessor p c = c)
    (hNonnegative : ∀ i : Nat, 0 ≤ cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) :
    ∃ B : Nat, ∀ j : Nat,
      runCount (halfWord (rows q L (n+j)) (fullWidth q L (n+j))) ≤ B := by
  have hFinite (s : Nat) :
      ∃ B : Nat, ∀ r : Nat, r < s →
        (iterate profileSuccessor r c).1.1.length ≤ B := by
    induction s with
    | zero =>
        refine ⟨0, ?_⟩
        intro r hr
        omega
    | succ s ih =>
        obtain ⟨B,hB⟩ := ih
        refine ⟨max B (iterate profileSuccessor s c).1.1.length, ?_⟩
        intro r hr
        by_cases hrs : r < s
        · exact Nat.le_trans (hB r hrs) (Nat.le_max_left _ _)
        · have he : r = s := by omega
          subst r
          exact Nat.le_max_right _ _
  obtain ⟨B,hB⟩ := hFinite p
  refine ⟨B, ?_⟩
  intro j
  rw [supplied_nondepleting_run_count
    q L threshold ha c p hp hReturn hNonnegative n hStart j]
  exact hB (j%p) (Nat.mod_lt j hp)

/-- At whole-period times the run count is fixed, while width grows.
Consequently no uniform bound can hold for all actual maximal-run lengths. -/
theorem supplied_nondepleting_unbounded_run_lengths
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p : Nat) (hp : 0 < p)
    (hReturn : iterate profileSuccessor p c = c)
    (hNonnegative : ∀ i : Nat, 0 ≤ cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) :
    ∀ M : Nat, ∃ k : Nat, ∃ r ∈ actualRuns q L (n+p*k), M < r.2 := by
  intro M
  classical
  apply Classical.byContradiction
  intro hNo
  have hShort (k : Nat) (r : PaperThreeRun.Run) (hr : r ∈ actualRuns q L (n+p*k)) :
      r.2 ≤ M := by
    have hn : ¬ M < r.2 := fun hLong => hNo ⟨k,r,hr,hLong⟩
    omega
  have hTail := supplied_nondepleting_tail
    q L threshold ha c p hp hReturn hNonnegative n hStart
  have hWindow (T : Nat) :
      CommonWindow q L threshold profileSuccessor c T 3 n :=
    fun j _ => hTail.2.1 j
  have hGrowth := supplied_nondepleting_period_growth
    q L threshold ha c p hp hReturn hNonnegative n hStart
  let G := profileGrowthCount c p
  have hPositive : 0 < G := hGrowth.2.1
  have hEven : G % 2 = 0 := hGrowth.2.2.1
  have hTwo : 2 ≤ G := by omega
  let k := c.1.1.length * M + 1
  have hReturnMul : iterate profileSuccessor (p*k) c = c := by
    have h := profile_cycle_phase c p hReturn 0 k
    simpa only [Nat.zero_add, iterate] using h
  have hDrift := (common_window_period_drift
    q L threshold ha c (p*k) 3 n (hWindow (p*k)) hReturnMul).2.2
  rw [profile_growth_count_period_mul c p k hReturn] at hDrift
  have hScale : k*2 ≤ k*G := Nat.mul_le_mul_left k hTwo
  dsimp only [G] at hScale
  have hLower : k ≤ halfWidth q L (n+p*k) := by omega
  have hReal := hTail.1 k
  have hLength : (actualRuns q L (n+p*k)).length = c.1.1.length := by
    simpa only [List.length_map] using congrArg List.length hReal.1.2.1
  have hUpper := expand_length_le (actualRuns q L (n+p*k)) M (hShort k)
  rw [actual_expanded_length, hLength] at hUpper
  dsimp only [k] at hLower
  omega

/-- A uniform actual maximal-run-length bound excludes this supplied
positive nondepleting full-Candidate period certificate. -/
theorem no_supplied_nondepleting_period_of_bounded_runs
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (p : Nat) (hp : 0 < p)
    (hReturn : iterate profileSuccessor p c = c)
    (hNonnegative : ∀ i : Nat, 0 ≤ cycleStockShift c p i)
    (n M : Nat)
    (hBound : ∀ j : Nat, ∀ r ∈ actualRuns q L (n+j), r.2 ≤ M) :
    ¬ Realizes q L threshold c (2*p+3) n := by
  intro hStart
  obtain ⟨k,r,hr,hLong⟩ := supplied_nondepleting_unbounded_run_lengths
    q L threshold ha c p hp hReturn hNonnegative n hStart M
  have hShort := hBound (p*k) r hr
  omega

#print axioms supplied_nondepleting_run_count
#print axioms supplied_nondepleting_run_count_bounded
#print axioms supplied_nondepleting_unbounded_run_lengths
#print axioms no_supplied_nondepleting_period_of_bounded_runs

end N152CarrySeparation.CarrySwitchOriginalPeriodicRunBounds
