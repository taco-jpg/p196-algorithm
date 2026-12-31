import P196.OriginalArithmeticGuard.CanonicalGrowingEntry
import P196.OriginalArithmeticGuard.GrowingCollarFiniteBad

/-!
Finite original Bad certificates remove actual small first-growing odd
entries from a hypothetical Closed/Safe language. The SAME accepted H2
source is retained. No acceptance of a canonical source is used.
-/
namespace P196.OriginalArithmeticGuard.SmallOddEntryExclusion

open DecimalDigits FoldedDecimal
open Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalArithmeticGuard
open P196.OriginalArithmeticGuard.TwoStepRefinement
open P196.OriginalArithmeticGuard.OddNearFullFirstEdge
open P196.OriginalArithmeticGuard.OddTwoStepNormalForm
open P196.OriginalArithmeticGuard.CanonicalGrowingEntry
open P196.OriginalArithmeticGuard.GrowingCollarFiniteBad

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem upper_zero_stock_recorded (a b c : Nat)
    (ha : a ≤ 9) (hb : b ≤ 8) (hc : UpperCaps a b c) :
    ∃ t : Nat, RecordedHit a (c / 2) 0 t := by
  rcases hc with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩
  · have ha' : a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by omega
    rcases ha' with rfl | rfl | rfl | rfl
    · exact ⟨12, by unfold RecordedHit; decide⟩
    · exact ⟨5, by unfold RecordedHit; decide⟩
    · exact ⟨10, by unfold RecordedHit; decide⟩
    · exact ⟨18, by unfold RecordedHit; decide⟩
  · have ha' : a = 8 ∨ a = 9 := by omega
    rcases ha' with rfl | rfl
    · exact ⟨16, by unfold RecordedHit; decide⟩
    · exact ⟨26, by unfold RecordedHit; decide⟩
  · have ha' : a = 9 := by omega
    subst a
    exact ⟨7, by unfold RecordedHit; decide⟩

private theorem provenance_terminal_accepted {N : Nat}
    (M : DFA N) (hc : Closed M) (v : Word) (m : Nat) (w : Word)
    (old : OddEntryProvenance M v m w) : M.accepts v := by
  rw [old.image]
  exact ready_step_accepted M hc (ready_step old.source_ready)
    (ready_step_accepted M hc old.source_ready old.source_accepted)

/-- An actual odd near-full entry with three pairs must have a flat first edge. -/
theorem provenance_three_pairs_flat {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (v w : Word)
    (old : OddEntryProvenance M v 3 w) :
    carry (columns w) (width w) = 0 := by
  by_cases hF : carry (columns w) (width w) = 0
  · exact hF
  · have hbound := old.first_edge.carry_bound
    have hG : carry (columns w) (width w) = 1 := by omega
    have hcaps := old.first_edge.growing_caps (by decide) hG
    obtain ⟨t, ht⟩ := upper_zero_stock_recorded _ _ _
      old.first_edge.prior.head_bound old.first_edge.prior.inner_bound hcaps
    have he := (provenance_canonical_middle M v 3 w old hG).2.2.2.2.2
    change v = stepWord (stepWord
      (GrowingCollarFamily.sourceWord
        (nextColumns (columns w) (width w) 0)
        (nextColumns (columns w) (width w) 3 / 2) 0)) at he
    have hav := provenance_terminal_accepted M hc v 3 w old
    have hbad := after_two_rejected M hc hs ht
    exact False.elim (hbad (by rw [← he]; exact hav))

/-- The one additionally recorded stock-one source removes this exact
five-pair cap at its SAME original first-growing entry. -/
theorem provenance_special_five_pairs_flat {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (v w : Word)
    (old : OddEntryProvenance M v 5 w)
    (hhead : nextColumns (columns w) (width w) 0 = 9)
    (hcenter : nextColumns (columns w) (width w) 5 = 10) :
    carry (columns w) (width w) = 0 := by
  by_cases hF : carry (columns w) (width w) = 0
  · exact hF
  · have hbound := old.first_edge.carry_bound
    have hG : carry (columns w) (width w) = 1 := by omega
    have he := (provenance_canonical_middle M v 5 w old hG).2.2.2.2.2
    change v = stepWord (stepWord
      (GrowingCollarFamily.sourceWord
        (nextColumns (columns w) (width w) 0)
        (nextColumns (columns w) (width w) 5 / 2) 1)) at he
    rw [hhead, hcenter] at he
    have hbad := after_two_rejected M hc hs
      (by unfold RecordedHit; decide : RecordedHit 9 5 1 11)
    have hav := provenance_terminal_accepted M hc v 5 w old
    exact False.elim (hbad (by rw [← he]; exact hav))

/-- Every actual first-growing odd-stock entry has at least three stock
positions: m-2 >= 3. This is an all-DFA necessary restriction. -/
theorem provenance_odd_growing_stock_lower {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (v : Word) (m : Nat) (w : Word)
    (old : OddEntryProvenance M v m w)
    (hm : 3 ≤ m) (hn : (m - 2) % 2 = 1)
    (hG : carry (columns w) (width w) = 1) : 5 ≤ m := by
  have hne : m ≠ 3 := by
    intro he
    subst m
    have hF := provenance_three_pairs_flat M hc hs v w old
    omega
  omega

/-- The (a,c)=(9,10) first-growing odd cap has at least five stock positions. -/
theorem provenance_special_growing_stock_lower {N : Nat} (M : DFA N)
    (hc : Closed M) (hs : Safe M) (v : Word) (m : Nat) (w : Word)
    (old : OddEntryProvenance M v m w)
    (hm : 3 ≤ m) (hn : (m - 2) % 2 = 1)
    (hG : carry (columns w) (width w) = 1)
    (hhead : nextColumns (columns w) (width w) 0 = 9)
    (hcenter : nextColumns (columns w) (width w) m = 10) : 7 ≤ m := by
  have h5 := provenance_odd_growing_stock_lower M hc hs v m w old hm hn hG
  have hne : m ≠ 5 := by
    intro he
    subst m
    have hF := provenance_special_five_pairs_flat M hc hs v w old hhead hcenter
    omega
  omega

#print axioms provenance_three_pairs_flat
#print axioms provenance_special_five_pairs_flat
#print axioms provenance_odd_growing_stock_lower
#print axioms provenance_special_growing_stock_lower

end P196.OriginalArithmeticGuard.SmallOddEntryExclusion
