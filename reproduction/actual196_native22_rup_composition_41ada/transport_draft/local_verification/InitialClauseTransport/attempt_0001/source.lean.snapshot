import P196.FoldedDFAMonitor.Native22Refutation.CoreData
import P196.FoldedDFAMonitor.Native22Refutation.ChunkedLookup
import P196.FoldedDFAMonitor.Native22Refutation.RupComposition

namespace Agent104.DFASafety.Native22Refutation.InitialClauseTransport
open Std.Sat
open Agent104.DFASafety.Native22Refutation.LookupRepair
open Agent104.DFASafety.Native22Refutation.RupComposition
set_option Elab.async false
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

/-- References the unchanged77 accepted initial-core blocks; no clause literals are copied. -/
def initialChunks : List (Nat × List (CNF.Clause Nat)) :=
  [(256, compactBlock000), (256, compactBlock001), (256, compactBlock002), (256, compactBlock003), (256, compactBlock004), (256, compactBlock005), (256, compactBlock006), (256, compactBlock007), (256, compactBlock008), (256, compactBlock009), (256, compactBlock010), (256, compactBlock011), (256, compactBlock012), (256, compactBlock013), (256, compactBlock014), (256, compactBlock015), (256, compactBlock016), (256, compactBlock017), (256, compactBlock018), (256, compactBlock019), (256, compactBlock020), (256, compactBlock021), (256, compactBlock022), (256, compactBlock023), (256, compactBlock024), (256, compactBlock025), (256, compactBlock026), (256, compactBlock027), (256, compactBlock028), (256, compactBlock029), (256, compactBlock030), (256, compactBlock031), (256, compactBlock032), (256, compactBlock033), (256, compactBlock034), (256, compactBlock035), (256, compactBlock036), (256, compactBlock037), (256, compactBlock038), (256, compactBlock039), (256, compactBlock040), (256, compactBlock041), (256, compactBlock042), (256, compactBlock043), (256, compactBlock044), (256, compactBlock045), (256, compactBlock046), (256, compactBlock047), (256, compactBlock048), (256, compactBlock049), (256, compactBlock050), (256, compactBlock051), (256, compactBlock052), (256, compactBlock053), (256, compactBlock054), (256, compactBlock055), (256, compactBlock056), (256, compactBlock057), (256, compactBlock058), (256, compactBlock059), (256, compactBlock060), (256, compactBlock061), (256, compactBlock062), (256, compactBlock063), (256, compactBlock064), (256, compactBlock065), (256, compactBlock066), (256, compactBlock067), (256, compactBlock068), (256, compactBlock069), (256, compactBlock070), (256, compactBlock071), (256, compactBlock072), (256, compactBlock073), (256, compactBlock074), (256, compactBlock075), (6, compactBlock076)]

private theorem lengths_checked :
    initialChunks.all (fun c => decide (c.1 = c.2.length)) = true := by
  decide +kernel

theorem initialChunks_valid : ∀ c ∈ initialChunks, c.1 = c.2.length := by
  simpa only [List.all_eq_true, decide_eq_true_eq] using lengths_checked

theorem initial_width_sum : (initialChunks.map Prod.fst).sum = 19462 := by
  decide +kernel

theorem initial_flatMap_exact : initialChunks.flatMap Prod.snd = compactCore := by
  rw [List.flatMap_def]
  unfold initialChunks compactCore
  rfl

def initialClause (i : Fin 19462) : CNF.Clause Nat :=
  (chunkedLookup initialChunks i.val).getD []

theorem initialClause_mem (i : Fin 19462) : initialClause i ∈ compactCore := by
  have hi : i.val < (initialChunks.map Prod.fst).sum := by
    rw [initial_width_sum]
    exact i.isLt
  have hm := chunkedLookup_getD_mem initialChunks initialChunks_valid [] i.val hi
  simpa only [initial_flatMap_exact] using hm

/-- Every initial clause has its original-core consequence proof, with no per-clause rechecking. -/
theorem initialClause_entailed (i : Fin 19462) :
    EntailsClause compactCore (initialClause i) := by
  intro a ha
  exact List.all_eq_true.mp ha (initialClause i) (initialClause_mem i)

#print axioms initialChunks_valid
#print axioms initial_width_sum
#print axioms initial_flatMap_exact
#print axioms initialClause_mem
#print axioms initialClause_entailed

end Agent104.DFASafety.Native22Refutation.InitialClauseTransport
