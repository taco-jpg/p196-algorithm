import P196.UniformCapLeftTailDynamics.DomainData
import P196.Agent2SaturatedProfile.ExteriorCharge

/-! Additive assembly of exact per-phase domain statistics.
The existing natural-list sum lemma is reused; all domain data are unchanged. -/
namespace UniformCapLeftTailDomains
open N76UniformCapGluing N76UniformCapAccounting N76LiteralBridge
open UniformCapLeftTailDynamics
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

def phaseCountBatch (j : Nat) : List Nat :=
  (List.range 38).map (fun i => i+38*j)

def CountBatch (r : Nat) (ts : List Nat) (n s d : Nat) : Prop :=
  (ts.map (fun t => (admissibleLast r t).length)).sum=n ∧
  (ts.filter (fun t => decide ((admissibleLast r t).length=1))).length=s ∧
  (ts.filter (fun t => decide ((admissibleLast r t).length=2))).length=d ∧
  ∀ t∈ts, (admissibleLast r t).Nodup

theorem count_batch_append {r : Nat} {A B : List Nat}
    {nA sA dA nB sB dB : Nat}
    (hA : CountBatch r A nA sA dA) (hB : CountBatch r B nB sB dB) :
    CountBatch r (A++B) (nA+nB) (sA+sB) (dA+dB) := by
  rcases hA with ⟨hAn,hAs,hAd,hAN⟩
  rcases hB with ⟨hBn,hBs,hBd,hBN⟩
  refine ⟨?_,?_,?_,?_⟩
  · simp only [List.map_append,Agent2Exterior.sum_append,hAn,hBn]
  · simp only [List.filter_append,List.length_append,hAs,hBs]
  · simp only [List.filter_append,List.length_append,hAd,hBd]
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hAN t ht
    · exact hBN t ht

theorem phase_count_batches_cover :
    (((((phaseCountBatch 0++phaseCountBatch 1)++phaseCountBatch 2)++phaseCountBatch 3)++phaseCountBatch 4)++phaseCountBatch 5)=List.range 228 := by decide +kernel

#print axioms count_batch_append
#print axioms phase_count_batches_cover
end UniformCapLeftTailDomains
