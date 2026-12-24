import P196.Direct196Overflow.AZeroMaskedCentreChecks

/-!
Bounded semantic consequence of the retained masked table certificates.
The original Agent107 transitions, coupled emissions and existing Route
choices are contained in OriginalMaskedStep. MiddleTrace retains every
actual low-to-high carry meeting. This module makes no all-width or
actual-orbit assertion.
-/
namespace Direct196Overflow.AZeroMaskedCentre
open Direct196Overflow.AZeroTenLayerStrip
set_option autoImplicit false
set_option Elab.async false

theorem masked_path_in_frontier (m b : Nat) (hc : Cases m b)
    (path : Nat → MaskedNode) (h0 : path 0 = initialMasked)
    (k : Nat) (hk : k ≤ horizon m b)
    (hstep : ∀ i, i < k →
      OriginalMaskedStep (columnSpec m b i) (path i) (path (i+1))) :
    path k ∈ frontier m b k := by
  have hall : ∀ j, j ≤ k → path j ∈ frontier m b j := by
    intro j
    induction j with
    | zero =>
      intro hj
      rw [h0]
      simp [frontier,tableId,table]
    | succ j ih =>
      intro hj
      have hold := ih (by omega)
      have hr := finite_rows_closed m b hc j (by omega)
      have hn := original_masked_step_complete (columnSpec m b j)
        (path j) (path (j+1)) (hstep j (by omega))
      unfold checkRow at hr
      have ha := (List.all_eq_true.mp hr) (path j) hold
      exact of_decide_eq_true ((List.all_eq_true.mp ha) (path (j+1)) hn)
  exact hall k (Nat.le_refl k)

theorem bounded_path_centre_result_ne (m b : Nat) (hc : Cases m b)
    (path : Nat → MaskedNode) (h0 : path 0 = initialMasked)
    (k : Nat) (hlo : m+5 ≤ k) (hhi : k ≤ horizon m b)
    (hstep : ∀ i, i < k →
      OriginalMaskedStep (columnSpec m b i) (path i) (path (i+1)))
    (choice : Nat) (hchoice : choice < 11) :
    centreResult (path k) choice ≠ some 7 := by
  have hm := masked_path_in_frontier m b hc path h0 k hhi hstep
  have hc := finite_centres_closed m b hc k hlo hhi
  unfold checkCentre at hc
  have hall := (List.all_eq_true.mp hc) (path k) hm
  exact of_decide_eq_true
    ((List.all_eq_true.mp hall) choice (List.mem_range.mpr hchoice))

/-- No full-mask physical middle completion in the saved finite ranges:
m5 uses depths10..12, and m6 uses depths11..16. -/
theorem bounded_path_no_full_middle (m b : Nat) (hc : Cases m b)
    (path : Nat → MaskedNode) (h0 : path 0 = initialMasked)
    (k : Nat) (hlo : m+5 ≤ k) (hhi : k ≤ horizon m b)
    (hstep : ∀ i, i < k →
      OriginalMaskedStep (columnSpec m b i) (path i) (path (i+1)))
    (choice : Nat) (hchoice : choice < 11)
    (hcentre : MiddleTrace 0 (path k).base.ports
      (seedMiddle choice) (path k).mask 7) : False := by
  have hne := bounded_path_centre_result_ne m b hc path h0 k hlo hhi
    hstep choice hchoice
  exact hne (middle_trace_result hcentre)

#print axioms masked_path_in_frontier
#print axioms bounded_path_centre_result_ne
#print axioms bounded_path_no_full_middle
end Direct196Overflow.AZeroMaskedCentre
