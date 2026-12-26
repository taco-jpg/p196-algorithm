import P196.Dynamics.RepunitQuotients.Predecessors.ShortRows

namespace PaperX07Predecessors

def shortEnumeration : List Prefix := choices.flatMap shortRow

set_option maxRecDepth 10000 in
theorem short_enumeration : shortEnumeration = shortCandidates := by
  unfold shortEnumeration
  rw [show choices = [-9,-8,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,6,7,8,9] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil]
  simp only [short_row_neg9, short_row_neg8, short_row_neg7, short_row_neg6, short_row_neg5, short_row_neg4, short_row_neg3, short_row_neg2, short_row_neg1, short_row_0, short_row_1, short_row_2, short_row_3, short_row_4, short_row_5, short_row_6, short_row_7, short_row_8, short_row_9, List.nil_append, List.append_nil]

theorem mem_choices (x : Int) (hl : -9 ≤ x) (hh : x ≤ 9) : x ∈ choices := by
  unfold choices
  apply List.mem_map.mpr
  refine ⟨(x + 9).toNat, ?_, ?_⟩
  · apply List.mem_range.mpr
    omega
  · omega

theorem short_test_candidates (r : Prefix) (b c : Bool)
    (hv : Valid r) (ht : ShortTest r b c) : r ∈ shortCandidates := by
  have h0 := short_first_difference r b c hv ht
  have hp : shortPossible r = true := by
    simp only [shortPossible, List.any_eq_true]
    refine ⟨b, by cases b <;> simp, c, by cases c <;> simp, ?_⟩
    exact decide_eq_true ht
  rw [← short_enumeration]
  apply List.mem_flatMap.mpr
  refine ⟨r.r1, mem_choices _ hv.2.2.1 hv.2.2.2.1, ?_⟩
  apply List.mem_filter.mpr
  refine ⟨?_, hp⟩
  apply List.mem_flatMap.mpr
  refine ⟨r.r2, mem_choices _ hv.2.2.2.2.1 hv.2.2.2.2.2.1, ?_⟩
  apply List.mem_map.mpr
  refine ⟨r.r3, mem_choices _ hv.2.2.2.2.2.2.1 hv.2.2.2.2.2.2.2, ?_⟩
  cases r
  simp_all


end PaperX07Predecessors
