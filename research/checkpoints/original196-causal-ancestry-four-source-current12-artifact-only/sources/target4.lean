import P196.OriginalCountObserver.TenthModElevenFibreThree

/-!
Exact H10 classification of thirteen explicitly displayed stage34 words.
The supplied list premise is retained in every classification theorem.
This module does not prove completeness of an externally computed
fullRawSignature fibre and does not claim all-time palindrome exclusion.
-/
namespace P196.OriginalCountObserver.TenthModElevenFibreThirteen

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open Agent107.FoldedTransducer.FirstCountFourModEleven
open P196.OriginalCountObserver.ThirdModElevenAliasExclusion
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalCountObserver.TenthModElevenFibreThree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def stage34Actual : Word := ⟨[15, 9, 3, 18, 1, 12, 4, 0], some 10⟩

def stage34Rejected : List Word :=
  [⟨[17, 7, 8, 9, 16, 1, 4, 0], some 10⟩,
   ⟨[17, 9, 8, 5, 16, 3, 4, 0], some 10⟩,
   ⟨[15, 5, 8, 9, 18, 3, 4, 0], some 10⟩,
   ⟨[13, 9, 3, 14, 4, 6, 4, 0], some 10⟩,
   ⟨[15, 9, 8, 1, 18, 7, 4, 0], some 10⟩,
   ⟨[15, 11, 7, 17, 17, 9, 4, 0], some 10⟩,
   ⟨[11, 7, 12, 1, 18, 9, 4, 0], some 10⟩,
   ⟨[13, 9, 3, 14, 3, 16, 4, 0], some 10⟩,
   ⟨[13, 3, 8, 9, 16, 1, 8, 4], some 10⟩,
   ⟨[15, 3, 4, 9, 18, 1, 8, 4], some 10⟩,
   ⟨[11, 1, 8, 9, 18, 3, 8, 4], some 10⟩,
   ⟨[15, 11, 7, 17, 9, 1, 12, 8], some 10⟩]

def stage34Fibre13 : List Word := stage34Actual :: stage34Rejected

theorem stage34_actual_step : stepWord nextActual = stage34Actual := by
  decide

theorem stage34_actual_has_ten_history : ModElevenHistory 10 stage34Actual := by
  have h := history_forward_closed 10 nextActual next_actual_has_ten_history
  simpa only [stage34_actual_step] using h

private theorem stage34_rejections_checked :
    stage34Rejected.all (fun w => decide (historyCheck 10 w = false)) = true := by
  decide

theorem history_ten_thirteen_iff (w : Word) (hw : w ∈ stage34Fibre13) :
    ModElevenHistory 10 w ↔ w = stage34Actual := by
  constructor
  · intro h
    simp only [stage34Fibre13, List.mem_cons] at hw
    rcases hw with he | hr
    · exact he
    · have hn : historyCheck 10 w = false :=
        of_decide_eq_true (List.all_eq_true.mp stage34_rejections_checked w hr)
      have hc := (history_check_exact 10 w).mpr h
      have hfalse : (false : Bool) = true := hn.symm.trans hc
      cases hfalse
  · intro he
    rw [he]
    exact stage34_actual_has_ten_history

private theorem stage34_startup_disjoint :
    stage34Fibre13.all (fun w => decide (w ∉ startupFifteen)) = true := by
  decide

theorem domain_thirteen_iff (w : Word) (hw : w ∈ stage34Fibre13) :
    TenthHistoryDomain w ↔ w = stage34Actual := by
  constructor
  · rintro (hs | hh)
    · have hn : w ∉ startupFifteen :=
        of_decide_eq_true (List.all_eq_true.mp stage34_startup_disjoint w hw)
      exact False.elim (hn hs)
    · exact (history_ten_thirteen_iff w hw).mp hh
  · intro he
    exact Or.inr ((history_ten_thirteen_iff w hw).mpr he)

theorem literal196_thirteen_unique (k : Nat)
    (hw : foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 ∈ stage34Fibre13) :
    foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 = stage34Actual :=
  (domain_thirteen_iff _ hw).mp (tenth_domain_literal_all_times k)

theorem canonical_thirteen_unique
    (d q : Nat → Nat) (L k : Nat) (hCan : Canonical 196 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) (hk : 15 ≤ k)
    (hw : foldPrefix (iterPairs q L k).1 (iterPairs q L k).2 ∈ stage34Fibre13) :
    foldPrefix (iterPairs q L k).1 (iterPairs q L k).2 = stage34Actual :=
  (history_ten_thirteen_iff _ hw).mp
    (canonical_history_after d q L 10 k hCan hRep hk)

#print axioms stage34_actual_step
#print axioms stage34_actual_has_ten_history
#print axioms history_ten_thirteen_iff
#print axioms domain_thirteen_iff
#print axioms literal196_thirteen_unique
#print axioms canonical_thirteen_unique

end P196.OriginalCountObserver.TenthModElevenFibreThirteen
