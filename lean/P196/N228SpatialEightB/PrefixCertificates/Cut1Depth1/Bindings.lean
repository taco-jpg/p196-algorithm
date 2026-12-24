import P196.N228SpatialEightB.PrefixCertificates.Cut1Depth1.Data
import P196.N228SpatialEightB.PrefixCertificates.CompressedCheck

/-! Bind the frozen first-level labels to their empty-prefix universe.
All original 228 labels are retained; no cap rows are identified. -/
namespace N228SpatialEightB.PrefixCertificates.Cut1Depth1
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def priorIndex : PotentialTree := .node 0 1 .empty .empty

theorem labels_length : labels.length=228 := by decide +kernel

private theorem empty_prior_data :
    labels.all (fun L => decide (L.prior=[[]]))=true := by decide +kernel

theorem prior_eq_empty (t : Nat) : (labelsAt t).prior=[[]] := by
  have hn : t%228<labels.length := by
    rw [labels_length]
    exact Nat.mod_lt _ (by decide)
  have hm : labelsAt t ∈ labels := by
    change labels.getD (t%228) ⟨[],[],.empty⟩ ∈ labels
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hn]
    exact List.getElem_mem hn
  exact of_decide_eq_true (List.all_eq_true.mp empty_prior_data (labelsAt t) hm)

theorem empty_mem_prior (t : Nat) : [] ∈ (labelsAt t).prior := by
  rw [prior_eq_empty]
  simp only [List.mem_cons,List.not_mem_nil,or_false]

theorem empty_prior_cover (T : Labels) (h : T.prior=[[]]) :
    priorCoverB T priorIndex=true := by
  unfold priorCoverB
  rw [h]
  decide +kernel

theorem target_cover (t : Nat) : priorCoverB (labelsAt t) priorIndex=true :=
  empty_prior_cover (labelsAt t) (prior_eq_empty t)

#print axioms labels_length
#print axioms prior_eq_empty
#print axioms empty_mem_prior
#print axioms target_cover
end N228SpatialEightB.PrefixCertificates.Cut1Depth1
