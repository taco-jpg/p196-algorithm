import P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine

/-!
Exact H10 classification of three displayed words at holikpljI.
Every classification retains explicit list membership. The external
full-observer-fibre exhaustion remains computational; this module does
not introduce a signature-equality-to-list-membership premise or claim.
-/
namespace P196.OriginalCountObserver.TenthModElevenFibreThree

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open Agent107.FoldedTransducer.FirstCountFourModEleven
open P196.OriginalCountObserver.ThirdModElevenAliasExclusion
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def nextActual : Word := ⟨[7, 14, 11, 8, 10, 15, 11, 9], some 14⟩

def nextFibre3 : List Word :=
  [⟨[5, 12, 13, 10, 10, 15, 11, 9], some 14⟩,
   nextActual,
   ⟨[5, 12, 11, 8, 12, 17, 11, 9], some 14⟩]

theorem next_actual_step : stepWord actualTarget = nextActual := by
  decide

/-- Reuse the complete positive H10 witness and its all-width closure. -/
theorem next_actual_has_ten_history : ModElevenHistory 10 nextActual := by
  have h := history_forward_closed 10 actualTarget actual_has_ten_history
  simpa only [next_actual_step] using h

/-- Exact ordinary finite inverse checks, with all Ready and original
step conditions retained by the imported historyCheck definition. -/
private theorem rejected_next_checked :
    historyCheck 10 ⟨[5, 12, 13, 10, 10, 15, 11, 9], some 14⟩ = false ∧
    historyCheck 10 ⟨[5, 12, 11, 8, 12, 17, 11, 9], some 14⟩ = false := by
  decide

theorem history_ten_three_iff (w : Word) (hw : w ∈ nextFibre3) :
    ModElevenHistory 10 w ↔ w = nextActual := by
  constructor
  · intro h
    simp only [nextFibre3, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · have hc := (history_check_exact 10
        ⟨[5, 12, 13, 10, 10, 15, 11, 9], some 14⟩).mpr h
      have hfalse : (false : Bool) = true := rejected_next_checked.1.symm.trans hc
      cases hfalse
    · rfl
    · have hc := (history_check_exact 10
        ⟨[5, 12, 11, 8, 12, 17, 11, 9], some 14⟩).mpr h
      have hfalse : (false : Bool) = true := rejected_next_checked.2.symm.trans hc
      cases hfalse
  · intro he
    rw [he]
    exact next_actual_has_ten_history

private theorem next_startup_disjoint :
    nextFibre3.all (fun w => decide (w ∉ startupFifteen)) = true := by
  decide

theorem domain_three_iff (w : Word) (hw : w ∈ nextFibre3) :
    TenthHistoryDomain w ↔ w = nextActual := by
  constructor
  · rintro (hs | hh)
    · have hn : w ∉ startupFifteen :=
        of_decide_eq_true (List.all_eq_true.mp next_startup_disjoint w hw)
      exact False.elim (hn hs)
    · exact (history_ten_three_iff w hw).mp hh
  · intro he
    exact Or.inr ((history_ten_three_iff w hw).mpr he)

theorem literal196_three_unique (k : Nat)
    (hw : foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 ∈ nextFibre3) :
    foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 = nextActual :=
  (domain_three_iff _ hw).mp (tenth_domain_literal_all_times k)

theorem canonical_three_unique
    (d q : Nat → Nat) (L k : Nat) (hCan : Canonical 196 d L)
    (hRep : ∀ i, i < L → columnSum d L i = q i) (hk : 15 ≤ k)
    (hw : foldPrefix (iterPairs q L k).1 (iterPairs q L k).2 ∈ nextFibre3) :
    foldPrefix (iterPairs q L k).1 (iterPairs q L k).2 = nextActual :=
  (history_ten_three_iff _ hw).mp
    (canonical_history_after d q L 10 k hCan hRep hk)

#print axioms next_actual_step
#print axioms next_actual_has_ten_history
#print axioms history_ten_three_iff
#print axioms domain_three_iff
#print axioms literal196_three_unique
#print axioms canonical_three_unique

end P196.OriginalCountObserver.TenthModElevenFibreThree
