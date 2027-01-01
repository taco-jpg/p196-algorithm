import P196.CarrySwitchOriginalActualNondepletingTail

/-!
Finite original-Bad tests for one actual nondepleting full-Candidate cycle.
The original BadWord, numeric step/orbit, seed, and profile definitions are
unchanged. Positive reduced run lengths retain exactly the run labels, while
Realizes retains the true center. Consequently BadWord is periodic although
complete rows and stock lengths need not repeat.

The finite safety tests, exact full return, all-coordinate nonnegative shifts,
and any finite prefix needed for the literal 196 conclusion remain explicit.
No DFA obstruction or existence of a cycle/certificate is asserted.
SOURCE_ONLY_NOT_COMPILED.
-/
namespace N152CarrySeparation.CarrySwitchOriginalPeriodicSafety

open PaperThreeRun (Run Reduced expand)
open N152CarrySeparation.CarrySwitchPhysicalSeeds
  (coefficientWord halfWord centerWord physical_carry_tracks)
open N152CarrySeparation.CarrySwitchPhysicalEvolution
  (rows fullWidth original_row_bounds)
open N152CarrySeparation.CarrySwitchMaximalRuns
  (actualRuns reducedRuns_spec)
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily
  (Candidate ActualProfile)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes)
open N152CarrySeparation.CarrySwitchOriginalPhysicalPeriodicity
  (profileSuccessor)
open N152CarrySeparation.CarrySwitchStockCycleReturns
  (cycleStockShift profile_cycle_phase)
open N152CarrySeparation.CarrySwitchOriginalActualNondepletingTail
  (actual_supplied_nondepleting_tail actual_nondepleting_tail)
open P196.OriginalArithmeticGuard.FinitePredecessorCoverage (iterate)

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The two original coefficient tests on a finite control and true center.
For an admissible row the positive outer coefficient makes the second test's
original head=11 requirement automatic. This is not a replacement BadWord. -/
def badControl (c : Candidate) : Prop :=
  (∀ a ∈ c.1.1 ++ c.1.2, a ≤ 9) ∨
  (∀ a ∈ c.1.1 ++ c.1.2, a = 0 ∨ a = 11)

private theorem all_expand_iff (rs : List Run) (hr : Reduced rs)
    (P : Nat → Prop) :
    (∀ a ∈ expand rs, P a) ↔ (∀ a ∈ rs.map Prod.fst, P a) := by
  induction rs with
  | nil => simp only [expand, List.map_nil]
  | cons r rs ih =>
      rcases r with ⟨a,m⟩
      have hm : m ≠ 0 := Nat.ne_of_gt hr.1
      have hTail := ih hr.2.2
      simp only [expand, List.forall_mem_append, List.forall_mem_replicate,
        hm, false_or, List.map_cons, List.forall_mem_cons, hTail]

private theorem all_coefficientWord_iff (q : Nat → Nat) (L : Nat)
    (P : Nat → Prop) :
    (∀ a ∈ coefficientWord q L, P a) ↔
      (∀ i, i < L → P (q i)) := by
  constructor
  · intro h i hi
    exact h (q i) (List.mem_ofFn.mpr ⟨⟨i,hi⟩,rfl⟩)
  · intro h a ha
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp ha
    rw [← hi]
    exact h i.val i.isLt

private theorem all_half_center_iff (q : Nat → Nat) (L : Nat)
    (hSym : ∀ i, i < L → q i = q (L-1-i)) (P : Nat → Prop) :
    (∀ i, i < L → P (q i)) ↔
      (∀ a ∈ halfWord q L ++ centerWord q L, P a) := by
  apply (all_coefficientWord_iff q L P).symm.trans
  rw [(physical_carry_tracks q L hSym).whole_word]
  constructor
  · intro h a ha
    exact h a (List.mem_append_left _ ha)
  · intro h a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact h a ha
    · exact h a (List.mem_append_left _ (List.mem_reverse.mp ha))

/-- On one original realized row, both BadWord arms depend only on the
exact ordered labels and true center. No stock value is changed. -/
theorem realizes_bad_iff
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (K n : Nat)
    (h : Realizes q L threshold c K n) :
    FoldedDecimal.BadWord (fullWidth q L n) (rows q L n) ↔
      badControl c := by
  have hAd := (original_row_bounds q L ha n).1
  have hRuns :=
    reducedRuns_spec (halfWord (rows q L n) (fullWidth q L n))
  have hReduced : Reduced (actualRuns q L n) := hRuns.1
  have hExpand : expand (actualRuns q L n) =
      halfWord (rows q L n) (fullWidth q L n) := hRuns.2
  have hAll (P : Nat → Prop) :
      (∀ i, i < fullWidth q L n → P (rows q L n i)) ↔
        (∀ a ∈ c.1.1 ++ c.1.2, P a) := by
    apply (all_half_center_iff (rows q L n) (fullWidth q L n)
      hAd.2.2.2.1 P).trans
    rw [← hExpand, List.forall_mem_append, List.forall_mem_append,
      all_expand_iff (actualRuns q L n) hReduced P,
      h.1.2.1, h.1.2.2]
  change
    ((∀ i, i < fullWidth q L n → rows q L n i ≤ 9) ∨
      (rows q L n 0 = 11 ∧
        ∀ i, i < fullWidth q L n →
          rows q L n i = 0 ∨ rows q L n i = 11)) ↔
    ((∀ a ∈ c.1.1 ++ c.1.2, a ≤ 9) ∨
      (∀ a ∈ c.1.1 ++ c.1.2, a = 0 ∨ a = 11))
  constructor
  · intro hb
    rcases hb with hLow | ⟨_,hSparse⟩
    · exact Or.inl ((hAll (fun a => a ≤ 9)).mp hLow)
    · exact Or.inr ((hAll (fun a => a = 0 ∨ a = 11)).mp hSparse)
  · intro hb
    rcases hb with hLow | hSparse
    · exact Or.inl ((hAll (fun a => a ≤ 9)).mpr hLow)
    · have hFull := (hAll (fun a => a = 0 ∨ a = 11)).mpr hSparse
      refine Or.inr ⟨?_,hFull⟩
      have hHead := hFull 0 hAd.1
      have hPositive := hAd.2.1
      rcases hHead with hz | he
      · omega
      · exact he

/-- BadWord has the profile's exact period on the SAME supplied original
tail. This asserts no equality of complete rows or of stock lengths. -/
theorem actual_cycle_bad_periodic
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0 < p)
    (hReturn : iterate profileSuccessor p c = c)
    (hNonnegative : ∀ i : Nat, 0 ≤ cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) :
    ∀ j : Nat,
      FoldedDecimal.BadWord (fullWidth q L (n+j)) (rows q L (n+j)) ↔
      FoldedDecimal.BadWord (fullWidth q L (n+j%p)) (rows q L (n+j%p)) := by
  obtain ⟨_,hTail,_⟩ := actual_supplied_nondepleting_tail
    q L threshold ha c hc p hp hReturn hNonnegative n hStart
  intro j
  have hPhase : iterate profileSuccessor j c =
      iterate profileSuccessor (j%p) c := by
    have h := profile_cycle_phase c p hReturn (j%p) (j/p)
    rw [Nat.mod_add_div] at h
    exact h
  have hAt := realizes_bad_iff q L threshold ha
    (iterate profileSuccessor j c) 3 (n+j) (hTail j)
  have hFirst := realizes_bad_iff q L threshold ha
    (iterate profileSuccessor (j%p) c) 3 (n+j%p) (hTail (j%p))
  rw [hPhase] at hAt
  exact hAt.trans hFirst.symm

/-- All future original BadWord tests are equivalent to the finite first
period, with the supplied n retained on both sides. -/
theorem actual_cycle_safe_iff_finite
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0 < p)
    (hReturn : iterate profileSuccessor p c = c)
    (hNonnegative : ∀ i : Nat, 0 ≤ cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n) :
    (∀ j : Nat,
      ¬ FoldedDecimal.BadWord (fullWidth q L (n+j)) (rows q L (n+j))) ↔
    (∀ r : Nat, r < p →
      ¬ FoldedDecimal.BadWord (fullWidth q L (n+r)) (rows q L (n+r))) := by
  constructor
  · intro h r _
    exact h r
  · intro h j hb
    have hFirst := (actual_cycle_bad_periodic
      q L threshold ha c hc p hp hReturn hNonnegative n hStart j).mp hb
    exact h (j%p) (Nat.mod_lt j hp) hFirst

/-- The exact finite control test supplies arbitrarily late safe actual
tails. No earlier row is modified or presumed safe. -/
theorem actual_cycle_finite_control_safe_tail
    (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0 < p)
    (hReturn : iterate profileSuccessor p c = c)
    (hNonnegative : ∀ i : Nat, 0 ≤ cycleStockShift c p i)
    (hFinite : ∀ r : Nat, r < p →
      ¬ badControl (iterate profileSuccessor r c)) :
    ∀ T : Nat, ∃ n : Nat, T ≤ n ∧
      Realizes q L threshold c (2*p+3) n ∧
      ∀ j : Nat,
        ¬ FoldedDecimal.BadWord (fullWidth q L (n+j)) (rows q L (n+j)) := by
  intro T
  obtain ⟨n,hn,hAnchors,hRows,_,_⟩ :=
    actual_nondepleting_tail q L threshold ha c hc p hp hReturn hNonnegative T
  have hStart : Realizes q L threshold c (2*p+3) n := by
    simpa only [Nat.mul_zero,Nat.add_zero] using hAnchors 0
  refine ⟨n,hn,hStart,?_⟩
  apply (actual_cycle_safe_iff_finite
    q L threshold ha c hc p hp hReturn hNonnegative n hStart).mpr
  intro r hr hb
  exact hFinite r hr ((realizes_bad_iff q L threshold ha
    (iterate profileSuccessor r c) 3 (n+r) (hRows r).2.2.2).mp hb)

/-- Numeric soundness for the original seed and original orbit. The finite
prefix includes time n; BadWord at n+r concerns the NEXT numeric iterate. -/
theorem original_periodic_tail_isLychrel
    (seed : Nat) (d q : Nat → Nat) (L threshold : Nat)
    (hCanonical : DecimalDigits.Canonical seed d L)
    (hColumns : ∀ i, i < L → DecimalDigits.columnSum d L i = q i)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0 < p)
    (hReturn : iterate profileSuccessor p c = c)
    (hNonnegative : ∀ i : Nat, 0 ≤ cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n)
    (hPrefix : ∀ j : Nat, j ≤ n →
      ¬ Lychrel196.Palindrome (Lychrel196.orbit seed j))
    (hFinite : ∀ r : Nat, r < p →
      ¬ FoldedDecimal.BadWord (fullWidth q L (n+r)) (rows q L (n+r))) :
    Lychrel196.IsLychrel seed := by
  have hTail := (actual_cycle_safe_iff_finite
    q L threshold ha c hc p hp hReturn hNonnegative n hStart).mpr hFinite
  intro k
  by_cases hk : k ≤ n
  · exact hPrefix k hk
  · cases k with
    | zero => omega
    | succ j =>
        have hnj : n ≤ j := by omega
        have hSafe : ¬ FoldedDecimal.BadWord
            (fullWidth q L j) (rows q L j) := by
          simpa only [Nat.add_sub_of_le hnj] using hTail (j-n)
        obtain ⟨e,he,hRep⟩ :=
          OverflowCarryNormalization.iterPairs_representation
            seed d q L j hCanonical hColumns
        have hRepresented : FoldedDecimal.RepresentedBy
            (fun W Q => ¬ FoldedDecimal.BadWord W Q)
            (Lychrel196.orbit seed j) :=
          ⟨fullWidth q L j,rows q L j,e,he,hRep,hSafe⟩
        exact FoldedDecimal.representedBy_next_not_palindrome
          (fun W Q => ¬ FoldedDecimal.BadWord W Q)
          (fun _ _ h => h) (Lychrel196.orbit seed j) hRepresented

/-- Literal 196 specialization. Canonical digits, original column equality,
the finite prefix, and the finite period tests remain explicit premises. -/
theorem decimal196_of_periodic_tail
    (d q : Nat → Nat) (L threshold : Nat)
    (hCanonical : DecimalDigits.Canonical 196 d L)
    (hColumns : ∀ i, i < L → DecimalDigits.columnSum d L i = q i)
    (ha : FoldedDecimal.Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (p : Nat) (hp : 0 < p)
    (hReturn : iterate profileSuccessor p c = c)
    (hNonnegative : ∀ i : Nat, 0 ≤ cycleStockShift c p i)
    (n : Nat) (hStart : Realizes q L threshold c (2*p+3) n)
    (hPrefix : ∀ j : Nat, j ≤ n →
      ¬ Lychrel196.Palindrome (Lychrel196.orbit 196 j))
    (hFinite : ∀ r : Nat, r < p →
      ¬ FoldedDecimal.BadWord (fullWidth q L (n+r)) (rows q L (n+r))) :
    Lychrel196.Decimal196Conjecture := by
  exact original_periodic_tail_isLychrel
    196 d q L threshold hCanonical hColumns ha
    c hc p hp hReturn hNonnegative n hStart hPrefix hFinite

#print axioms realizes_bad_iff
#print axioms actual_cycle_bad_periodic
#print axioms actual_cycle_safe_iff_finite
#print axioms actual_cycle_finite_control_safe_tail
#print axioms original_periodic_tail_isLychrel
#print axioms decimal196_of_periodic_tail

end N152CarrySeparation.CarrySwitchOriginalPeriodicSafety
