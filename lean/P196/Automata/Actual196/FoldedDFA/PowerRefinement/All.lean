import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk00_0
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk01_0
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk01_1
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk02_0
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk02_1
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk02_2
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk03_0
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk04_0
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk04_1
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk04_2
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk05_0
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk06_0
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk07_0
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk07_1
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk08_0
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk08_1
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk09_0
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk09_1
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk10_0
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk11_0
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk12_0
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk13_0
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk14_0
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk15_0
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk15_1
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk16_0
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk16_1
import P196.Automata.Actual196.FoldedDFA.PowerRefinement.Chunk17_0

/-! Generated witness data for the tested powers of letter actions. -/
namespace Fusion196.PowerRefinement
open Fusion196.TransitionActions Fusion196.LocalCounts
open Agent104.DFASafety Agent107.FoldedTransducer Agent107.FoldedDFA
open Agent107.FoldedDFA.Encoding
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def certificates : List Certificate :=
  tableChunk00_0 ++ tableChunk01_0 ++ tableChunk01_1 ++ tableChunk02_0 ++ tableChunk02_1 ++ tableChunk02_2 ++ tableChunk03_0 ++ tableChunk04_0 ++ tableChunk04_1 ++ tableChunk04_2 ++ tableChunk05_0 ++ tableChunk06_0 ++ tableChunk07_0 ++ tableChunk07_1 ++ tableChunk08_0 ++ tableChunk08_1 ++ tableChunk09_0 ++ tableChunk09_1 ++ tableChunk10_0 ++ tableChunk11_0 ++ tableChunk12_0 ++ tableChunk13_0 ++ tableChunk14_0 ++ tableChunk15_0 ++ tableChunk15_1 ++ tableChunk16_0 ++ tableChunk16_1 ++ tableChunk17_0

theorem certificates_valid : certificates.all Certificate.valid = true := by
  simp only [certificates, List.all_append,
    verifiedChunk00_0, verifiedChunk01_0, verifiedChunk01_1, verifiedChunk02_0, verifiedChunk02_1, verifiedChunk02_2, verifiedChunk03_0, verifiedChunk04_0, verifiedChunk04_1, verifiedChunk04_2, verifiedChunk05_0, verifiedChunk06_0, verifiedChunk07_0, verifiedChunk07_1, verifiedChunk08_0, verifiedChunk08_1, verifiedChunk09_0, verifiedChunk09_1, verifiedChunk10_0, verifiedChunk11_0, verifiedChunk12_0, verifiedChunk13_0, verifiedChunk14_0, verifiedChunk15_0, verifiedChunk15_1, verifiedChunk16_0, verifiedChunk16_1, verifiedChunk17_0, Bool.and_self]

theorem recorded_powers_distinct {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) :
    ∀ key ∈ certificates.map Certificate.key, ¬ SameAction B.toDFA key.1 key.2 :=
  Fusion196.TransitionActions.row_sound _ (of_boolean B raw rb pass) certificates certificates_valid

def letters : List Nat := [1, 2, 4, 7, 8, 9, 15, 16]

theorem covered : ∀ x : Fin 19, x.val ∈ letters → ∀ b : Fin 13, 3 ≤ b.val →
    ([x.val], List.replicate b.val x.val) ∈ certificates.map Certificate.key := by
  decide +kernel

/-- Eight concrete letters differ from every tested higher power through twelve. -/
theorem short_powers_unequal {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true)
    (x : Fin 19) (hx : x.val ∈ letters) (b : Fin 13) (hb : 3 ≤ b.val) :
    ¬ SameAction B.toDFA [x.val] (List.replicate b.val x.val) :=
  recorded_powers_distinct B raw rb pass _ (covered x hx b hb)

#print axioms recorded_powers_distinct
#print axioms short_powers_unequal

end Fusion196.PowerRefinement
