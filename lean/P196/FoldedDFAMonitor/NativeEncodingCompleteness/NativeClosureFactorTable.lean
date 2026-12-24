import P196.FoldedDFAMonitor.NativeEncodingCompleteness.OutputFirstNativeClosure

/-! Exact finite grouping used by the closure encoder. -/
namespace Agent104.DFASafety.NativeVendor.Factored.Table
open Agent107.FoldedDFA
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def activePairs : List (Nat × Nat) :=
  (List.range 45).flatMap fun i =>
    ((List.range 19).filter fun a => !(stepRows i a).isEmpty).map fun a => (i, a)

def edgeRows : List ((Nat × Nat) × (Nat × Nat)) :=
  (List.range 45).flatMap fun i =>
    (List.range 19).flatMap fun a =>
      (stepRows i a).map fun target => ((i, a), target)

def edgeTargets : List (Nat × Nat) :=
  (edgeRows.map Prod.snd).eraseDups

def sourcePairs (target : Nat × Nat) : List (Nat × Nat) :=
  ((edgeRows.filter fun row => row.2 == target).map Prod.fst).eraseDups

def singletonTargets : List (Nat × Nat) :=
  edgeTargets.filter fun target => (sourcePairs target).length == 1

def multipleTargets : List (Nat × Nat) :=
  edgeTargets.filter fun target => (sourcePairs target).length != 1

def collectLinks : Nat :=
  (edgeTargets.map fun target =>
    if (sourcePairs target).length == 1 then 0 else (sourcePairs target).length).sum

def allFinishes : List FinishRow :=
  (List.range 45).flatMap fun i =>
    (List.range 11).flatMap fun z => finishRows i z

def shortFinishes : List FinishRow :=
  allFinishes.filter fun row => row.extra.isNone

def longFinishes : List FinishRow :=
  allFinishes.filter fun row => row.extra.isSome

def longTargets : List (Nat × Nat) :=
  (allFinishes.filterMap fun row => row.extra.map fun out => (out, row.slot)).eraseDups

def collected {N : Nat} (x : Nat → Nat → Fin N → Fin N → Prop)
    (target : Nat × Nat) (p b : Fin N) : Prop :=
  ∃ source ∈ sourcePairs target, x source.1 source.2 p b

theorem sourcePairs_mem_iff (i a j out : Nat) :
    (i, a) ∈ sourcePairs (j, out) ↔
      i < 45 ∧ a < 19 ∧ (j, out) ∈ stepRows i a := by
  simp [sourcePairs, edgeRows]

theorem edgeTargets_mem_iff (j out : Nat) :
    (j, out) ∈ edgeTargets ↔ EdgeTarget j out := by
  simp [edgeTargets, edgeRows, EdgeTarget]

theorem collected_singleton_eq {N : Nat}
    (x : Nat → Nat → Fin N → Fin N → Prop)
    (target source : Nat × Nat) (p b : Fin N)
    (h : sourcePairs target = [source]) :
    collected x target p b ↔ x source.1 source.2 p b := by
  simp [collected, h]

theorem exact_factor_counts :
    activePairs.length = 458 ∧ edgeRows.length = 872 ∧
    edgeTargets.length = 510 ∧ singletonTargets.length = 167 ∧
    multipleTargets.length = 343 ∧ collectLinks = 705 ∧
    shortFinishes.length = 46 ∧ longFinishes.length = 205 ∧
    longTargets.length = 19 := by
  decide +kernel

theorem factored_clause_count (N : Nat) :
    1 + activePairs.length * N^3 + edgeTargets.length * N^3 +
      (collectLinks + shortFinishes.length + longFinishes.length +
        longTargets.length) * N^2 =
      1 + 968 * N^3 + 975 * N^2 := by
  rcases exact_factor_counts with ⟨ha, he, ht, hs, hm, hc, hf, hl, hz⟩
  simp only [ha, ht, hc, hf, hl, hz]
  omega

#print axioms sourcePairs_mem_iff
#print axioms edgeTargets_mem_iff
#print axioms collected_singleton_eq
#print axioms exact_factor_counts
#print axioms factored_clause_count

def sourceOutputPairs : List (Nat × Nat) :=
  (edgeRows.map fun row => (row.1.1, row.2.2)).eraseDups

def targetInputPairs : List (Nat × Nat) :=
  (edgeRows.map fun row => (row.2.1, row.1.2)).eraseDups

def outputSources (target : Nat × Nat) : List (Nat × Nat) :=
  ((edgeRows.filter fun row => (row.2.1, row.1.2) == target).map
    fun row => (row.1.1, row.2.2)).eraseDups

def outputSingletons : List (Nat × Nat) :=
  targetInputPairs.filter fun target => (outputSources target).length == 1

def outputMultiples : List (Nat × Nat) :=
  targetInputPairs.filter fun target => (outputSources target).length != 1

def outputCollectLinks : Nat :=
  (targetInputPairs.map fun target =>
    if (outputSources target).length == 1 then 0 else (outputSources target).length).sum

def outputCollected {N : Nat} (z : Nat → Nat → Fin N → Fin N → Prop)
    (target : Nat × Nat) (a p' : Fin N) : Prop :=
  ∃ source ∈ outputSources target, z source.1 source.2 a p'

theorem outputSources_mem_iff (i out target letter : Nat) :
    (i, out) ∈ outputSources (target, letter) ↔
      i < 45 ∧ letter < 19 ∧ (target, out) ∈ stepRows i letter := by
  simp [outputSources, edgeRows]

theorem sourceOutputPairs_mem_iff (i out : Nat) :
    (i, out) ∈ sourceOutputPairs ↔ OutputFirst.SourceOutput i out := by
  simp [sourceOutputPairs, edgeRows, OutputFirst.SourceOutput]

theorem targetInputPairs_mem_iff (target letter : Nat) :
    (target, letter) ∈ targetInputPairs ↔ OutputFirst.TargetInput target letter := by
  simp [targetInputPairs, edgeRows, OutputFirst.TargetInput]

theorem outputCollected_singleton_eq {N : Nat}
    (z : Nat → Nat → Fin N → Fin N → Prop)
    (target source : Nat × Nat) (a p' : Fin N)
    (h : outputSources target = [source]) :
    outputCollected z target a p' ↔ z source.1 source.2 a p' := by
  simp [outputCollected, h]

theorem exact_output_factor_counts :
    sourceOutputPairs.length = 492 ∧ targetInputPairs.length = 80 ∧
    outputSingletons.length = 3 ∧ outputMultiples.length = 77 ∧
    outputCollectLinks = 869 := by
  decide +kernel

theorem output_factored_clause_count (N : Nat) :
    1 + sourceOutputPairs.length * N^3 + targetInputPairs.length * N^3 +
      (outputCollectLinks + shortFinishes.length + longFinishes.length +
        longTargets.length) * N^2 =
      1 + 572 * N^3 + 1139 * N^2 := by
  rcases exact_output_factor_counts with ⟨ho, hi, hs, hm, hc⟩
  rcases exact_factor_counts with ⟨ha, he, ht, hs', hm', hc', hf, hl, hz⟩
  simp only [ho, hi, hc, hf, hl, hz]
  omega

#print axioms outputSources_mem_iff
#print axioms sourceOutputPairs_mem_iff
#print axioms targetInputPairs_mem_iff
#print axioms outputCollected_singleton_eq
#print axioms exact_output_factor_counts
#print axioms output_factored_clause_count

end Agent104.DFASafety.NativeVendor.Factored.Table
