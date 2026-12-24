import P196.W20ScalarT240.PrefixWindowEdges
import P196.W20ScalarT240.SavedFiveCuts
import P196.W20ScalarT240.SavedFiveThreeCuts
import P196.W20ScalarT240.SavedFivePhase53

/-!
Composition of the existing seven actual-cap tuple exclusions with the
existing retained temporal relation. The same source, inward carry, and
successor remain together throughout the filter.
Source-only draft; canonical compilation, replay, and axiom audit pending.
No new tuple census or finite transition classification is introduced.
-/
namespace W20ScalarT240.PrefixWindowRefined
open PrefixWindow45 JointChargeSupport

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Reject only the seven already excluded complete observed prefixes. -/
def keepPrefixB (s : Nat) (Q : List Nat) : Bool :=
  if s = 49 then decide (Q ≠ [10,3,10])
  else if s = 50 then decide (Q ≠ [0,8,1])
  else if s = 52 then decide
    (Q ≠ [13,8,9] ∧ Q ≠ [13,8,13] ∧ Q ≠ [13,17,1] ∧ Q ≠ [13,17,5])
  else if s = 53 then decide (Q ≠ [12,18])
  else true

/-- The actual prefix survives. Outside the four listed phases the
predicate is identically true; no assertion about extra time rows is needed. -/
theorem caps_keep_prefixB (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) (s : Nat) :
    keepPrefixB s ((rows.getD (b+s) []).take (profileWidth s)) = true := by
  by_cases h49 : s = 49
  · subst s
    change decide ((rows.getD (b+49) []).take 3 ≠ [10,3,10]) = true
    simpa only [decide_eq_true_eq] using
      SavedFiveCuts.caps_phase49_bad_excluded_of_caps width rows hc b hb
  by_cases h50 : s = 50
  · subst s
    change decide ((rows.getD (b+50) []).take 3 ≠ [0,8,1]) = true
    simpa only [decide_eq_true_eq] using
      SavedFiveCuts.caps_phase50_bad_excluded_of_caps width rows hc b hb
  by_cases h52 : s = 52
  · subst s
    change decide
      ((rows.getD (b+52) []).take 3 ≠ [13,8,9] ∧
       (rows.getD (b+52) []).take 3 ≠ [13,8,13] ∧
       (rows.getD (b+52) []).take 3 ≠ [13,17,1] ∧
       (rows.getD (b+52) []).take 3 ≠ [13,17,5]) = true
    have hspecial :=
      SavedFiveSpecial52.caps_phase52_special_excluded_of_caps width rows hc b hb
    have hthree :=
      SavedFiveThreeCuts.caps_phase52_three_bad_excluded_of_caps width rows hc b hb
    simpa only [decide_eq_true_eq] using And.intro hspecial hthree
  by_cases h53 : s = 53
  · subst s
    change decide ((rows.getD (b+53) []).take 2 ≠ [12,18]) = true
    simpa only [decide_eq_true_eq] using
      SavedFivePhase53.caps_phase53_bad_excluded_of_caps width rows hc b hb
  simp only [keepPrefixB, if_neg h49, if_neg h50, if_neg h52, if_neg h53]

/-- Both endpoint tests apply to one original temporal triple. -/
def refinedEdgeTable (s : Nat) : List (List Nat × Nat × List Nat) :=
  (retainedEdgeTable s).filter fun e =>
    keepPrefixB s e.1 && keepPrefixB (s+1) e.2.2

theorem refined_edge_mem_of_retained (s : Nat) (Q Z : List Nat) (c : Nat)
    (hmem : (Q, c, Z) ∈ retainedEdgeTable s)
    (hQ : keepPrefixB s Q = true) (hZ : keepPrefixB (s+1) Z = true) :
    (Q, c, Z) ∈ refinedEdgeTable s := by
  unfold refinedEdgeTable
  apply List.mem_filter.mpr
  refine ⟨hmem, ?_⟩
  change (keepPrefixB s Q && keepPrefixB (s+1) Z) = true
  rw [Bool.and_eq_true]
  exact ⟨hQ, hZ⟩

/-- The elementary width argument is reused from PrefixWindowEdges'
private retained_width_step. Only this private arithmetic convenience is
copied; no domain table or accepted finite proof is inspected or rebuilt. -/
private theorem profile_width_step (s : Nat) (hs0 : 45 ≤ s) (hs1 : s ≤ 52) :
    0 < profileWidth s ∧ profileWidth s ≤ 4 ∧
      profileWidth (s+1) = profileWidth s - advance s := by
  by_cases ha : s % 4 = 0
  · have hs : s = 48 ∨ s = 52 := by omega
    rcases hs with rfl | rfl <;> decide
  · by_cases hs : s ≤ 48
    · have hn : s+1 ≤ 48 := by omega
      simp only [profileWidth, if_pos hs, if_pos hn, advance, if_neg ha,
        Nat.sub_zero] <;> omega
    · have hn0 : ¬s+1 ≤ 48 := by omega
      have hn1 : s+1 ≤ 52 := by omega
      simp only [profileWidth, if_neg hs, if_neg hn0, if_pos hs1,
        if_pos hn1, advance, if_neg ha, Nat.sub_zero] <;> omega

/-- No extra width premise: the existing caps_width_four supplies it.
The target width is the source width after the actual moving crop. -/
theorem caps_refined_edge_mem (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) (s : Nat)
    (hs0 : 45 ≤ s) (hs1 : s ≤ 52) :
    ((rows.getD (b+s) []).take (profileWidth s),
      highCarry (b+s) (rows.getD (b+s) []) (profileWidth s),
      (rows.getD (b+(s+1)) []).take (profileWidth s - advance s)) ∈
        refinedEdgeTable s := by
  have hm := caps_retained_edge_mem width rows
    (caps_width_four width rows hc) hc b hb s hs0 hs1
  have hQ := caps_keep_prefixB width rows hc b hb s
  have hZ := caps_keep_prefixB width rows hc b hb (s+1)
  have hstep : profileWidth (s+1) = profileWidth s - advance s :=
    (profile_width_step s hs0 hs1).2.2
  rw [hstep] at hZ
  exact refined_edge_mem_of_retained s _ _ _ hm hQ hZ

/-- Preserve the original source/carry/target flattening order. -/
def refinedFlatTable (s : Nat) : List (List Nat) :=
  (refinedEdgeTable s).map flattenRetainedEdge

theorem caps_refined_flat_mem (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) (s : Nat)
    (hs0 : 45 ≤ s) (hs1 : s ≤ 52) :
    (rows.getD (b+s) []).take (profileWidth s) ++
      [highCarry (b+s) (rows.getD (b+s) []) (profileWidth s)] ++
      (rows.getD (b+(s+1)) []).take (profileWidth s - advance s) ∈
        refinedFlatTable s := by
  unfold refinedFlatTable
  exact List.mem_map.mpr
    ⟨_, caps_refined_edge_mem width rows hc b hb s hs0 hs1, rfl⟩

#print axioms caps_keep_prefixB
#print axioms refined_edge_mem_of_retained
#print axioms caps_refined_edge_mem
#print axioms caps_refined_flat_mem
end W20ScalarT240.PrefixWindowRefined
