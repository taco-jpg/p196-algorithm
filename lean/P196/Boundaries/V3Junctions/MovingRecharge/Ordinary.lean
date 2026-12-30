import P196.Boundaries.V3Junctions.MovingRecharge.Coupled
import P196.Boundaries.V3Junctions.JunctionClosure.Step

/-! Variable inner cuts retain the original MovingWall checks.  The coupled
conversion is an ordinary decimal reverse-and-add identity, with the absorbed
inner tile charged to the inner-band counter.  No cycle is supplied. -/
namespace V3MovingRecharge.Ordinary
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3MovingRecharge.Coupled
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

def trimEdge (t r : Nat) (J K : List Nat) : MWEdge :=
  { edge t J K with pJR := r }

/-- An arbitrary nonnegative inner cut changes only the exact junction
splice. All other original conditions use the actual source carries. -/
theorem trim_edge_iff_junction (t r : Nat) (J K : List Nat)
    (hJ : ∀ v ∈ J, v ≤ 18) :
    mwedgeOK 10 (trimEdge t r J K) = true ↔
      mwNextJ 10 (B t) (U t) J (V t) (C t) =
        U (t + 1) ++ (K ++ rp (V (t + 1)) r) := by
  constructor
  · intro h
    simpa only [trimEdge, edge, rp_succ, rp_zero, List.append_nil] using
      (mwedgeOK_sound h).2.2.2.2.2.1
  · intro hj
    have hyp := background_hyp t J hJ
    obtain ⟨hg, hnp, hu, hv, hb, hc⟩ := nonjunction_checks t J hJ
    have hj' : mwNextJ 10 (B t) (U t) J (V t) (C t) =
        rp (U (t + 1)) 1 ++ (K ++ rp (V (t + 1)) r) := by
      simpa only [rp_succ, rp_zero, List.append_nil] using hj
    simp only [mwedgeOK, trimEdge, edge, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true]
    repeat' apply And.intro
    all_goals first | assumption | exact hyp.base | exact hyp.boundB | exact hyp.boundU |
      exact hyp.boundJ | exact hyp.boundV | exact hyp.boundC | exact hyp.neB |
      exact hyp.extB | exact hyp.neU | exact hyp.neV

private theorem junction_bounds (n q : Nat) :
    (∀ v ∈ J0 n q, v ≤ 18) ∧ (∀ v ∈ J1 n q, v ≤ 18) := by
  have h0 : ∀ v ∈ L0, v ≤ 18 := by decide +kernel
  have h1 : ∀ v ∈ L1, v ≤ 18 := by decide +kernel
  exact ⟨word_bound (Coupled.A0 n) R0 (q + 1)
    (word_bound L0 [14] (n + 1) h0 (by decide)) (by decide),
    word_bound (Coupled.A1 n) R1 q (word_bound L1 [4,4] n h1 (by decide)) (by decide)⟩

theorem coupled_edges (n q : Nat) :
    mwedgeOK 10 (trimEdge 2 1 (J0 n q) (J1 n q)) = true ∧
      mwedgeOK 10 (trimEdge 3 0 (J1 n q) (J2 n q)) = true := by
  constructor
  · apply (trim_edge_iff_junction 2 1 _ _ (junction_bounds n q).1).2
    simpa only [rp_succ, rp_zero, List.append_nil] using first_complete_splice n q
  · apply (trim_edge_iff_junction 3 0 _ _ (junction_bounds n q).2).2
    simpa only [rp_zero, List.append_nil] using second_complete_splice n q

/-- The complete two-step conversion acts on ordinary base-10 integers.
The outer counter stays fixed, while absorption of V4 costs one inner tile.
The two source integers are nonpalindromic; no claim about all time is made. -/
theorem ordinary_pair (a k n q : Nat) (ha : 2 ≤ a) (hk : 2 ≤ k) :
    ¬ IsPal 10 (val 10 (mwtm (B 2) (U 2) (J0 n q) (V 2) (C 2) a k)) ∧
    ¬ IsPal 10 (val 10 (mwtm (B 3) (U 3) (J1 n q) (V 3) (C 3) a k)) ∧
    step 10 (step 10 (val 10 (mwtm (B 2) (U 2) (J0 n q) (V 2) (C 2) a k))) =
      val 10 (mwtm (B 4) (U 4) (J2 n q) (V 4) (C 4) a (k - 1)) := by
  have h := coupled_edges n q
  have h0 := mwedge_step h.1 a k ha hk
  have h1 := mwedge_step h.2 a k ha hk
  have pc2 : pC 2 = 1 := by decide +kernel
  have pc3 : pC 3 = 1 := by decide +kernel
  have aa : a + 1 + 1 - 2 = a := by omega
  have kk : k + 1 + 1 - 2 = k := by omega
  have km : k + 0 + 1 - 2 = k - 1 := by omega
  simp only [trimEdge, edge, Nat.reduceAdd, pc2, pc3, aa, kk, km] at h0 h1
  exact ⟨h0.1, h1.1, by rw [h0.2, h1.2]⟩

#print axioms trim_edge_iff_junction
#print axioms coupled_edges
#print axioms ordinary_pair
end V3MovingRecharge.Ordinary
