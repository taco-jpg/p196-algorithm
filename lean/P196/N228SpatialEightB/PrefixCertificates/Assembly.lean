import P196.N228SpatialEightB.PrefixCertificates.Hierarchy
import P196.N228SpatialEightB.ShortBaseCover
import P196.N228SpatialEightB.HeadFromDomains
import P196.N228SpatialEightB.FourCuts

/-! Exact composition of the seven-level prefix certificates with
short-cap rejection and the verified all-cut peeling argument.
The finite checks remain explicit hypotheses until their literal
certificates have been compiled and replayed. No existence or
nonexistence conclusion about the uninstantiated data is claimed. -/
namespace N228SpatialEightB.PrefixCertificates

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

/-- Complete finite data at the four representative cuts imply exclusion
of every finite right cap for this spatial-eight bulk. The smallest
widths, each short-root acceptance check, and the head tests remain
separate explicit premises. -/
theorem no_right_caps228_of_literal_hierarchy
    (ranks : Nat → Nat → Nat) (labels : Nat → Nat → Nat → Labels)
    (hzero : ∀ s, s<4 → ∀ t, t<228 → [] ∈ (labels s 0 t).prior)
    (hlink : ∀ s, s<4 → ∀ k, k+1<7 → ∀ t, t<228 → ∀ A,
      A ∈ (labels s k t).kept → A ∈ (labels s (k+1) t).prior)
    (hcheck : ∀ s, s<4 → ∀ k, k<7 → ∀ t, t<228 →
      rowCheckB (actualRow t s) k (ranks s k)
        (labels s k t) (labels s k ((t+1)%228))=true)
    (hsmall : ∀ (R : Nat → List Nat) (s : Nat), s<4 →
      RightCaps228 R s → (R 0).length≤3 → False)
    (hbase : ∀ s, s<4 → ∀ k, 3≤k → k<7 →
      ((labels s (k-1) 0).kept).all (fun p => (List.range 19).all
        (fun z => decide (rightRunB 8 0 s (p++[z])=false)))=true)
    (hhead : ∀ s, s<4 → ∀ t, t<228 →
      ((labels s 6 t).kept).all
        (fun p => decide (p.head?=some (cell t s)))=true) :
    ∀ (R : Nat → List Nat) (s : Nat), ¬RightCaps228 R s := by
  apply no_right_caps228_of_four_cuts
  · intro R s hs hcap hn
    by_cases hle : (R 0).length≤3
    · exact hsmall R s hs hcap hle
    · let k := (R 0).length-1
      have hklo : 3≤k := by dsimp only [k]; omega
      have hkhi : k<7 := by dsimp only [k]; omega
      have hwidth : (R 0).length=k+1 := by dsimp only [k]; omega
      have hmem := prefix_hierarchy_kept R s k (ranks s) (labels s) hcap
        (by omega) (hzero s hs)
        (fun j hj => hlink s hs j (by omega))
        (fun j hj => hcheck s hs j (by omega)) (k-1) (by omega) 0 (by decide)
      have hroot : (R 0).take k ∈ (labels s (k-1) 0).kept := by
        simpa only [Nat.sub_add_cancel (by omega : 1≤k)] using hmem
      exact no_right_caps228_of_prefix_base ((labels s (k-1) 0).kept)
        R s k hwidth hroot (hbase s hs k hklo hkhi) hcap
  · intro R s hs hcap hn
    have hmem := prefix_hierarchy_kept R s 7 (ranks s) (labels s) hcap
      (by omega) (hzero s hs) (hlink s hs) (hcheck s hs) 6 (by decide)
    exact bulkHead228_of_prefix_domains R s (fun t => (labels s 6 t).kept)
      hmem (hhead s hs)

#print axioms no_right_caps228_of_literal_hierarchy
end N228SpatialEightB.PrefixCertificates
