import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter00
import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter01
import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter02
import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter03
import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter04
import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter05
import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter06
import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter07
import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter08
import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter09
import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter10
import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter11
import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter12
import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter13
import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter14
import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter15
import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter16
import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter17
import P196.Automata.Actual196.FoldedDFA.TransitionImages.Letter18

namespace Fusion196.TransitionImages
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Fusion196.FortyFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def bound : Nat → Nat
  | 0 => 6
  | 1 => 7
  | 2 => 7
  | 3 => 6
  | 4 => 9
  | 5 => 4
  | 6 => 7
  | 7 => 8
  | 8 => 5
  | 9 => 8
  | 10 => 6
  | 11 => 8
  | 12 => 4
  | 13 => 6
  | 14 => 7
  | 15 => 5
  | 16 => 7
  | 17 => 4
  | 18 => 4
  | _ => 0

/-- Per-letter lower bounds on the cardinalities of the transition images. -/
theorem all_images {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) (x : Fin 19) :
    ImageAtLeast B.toDFA x.val (bound x.val) := by
  have h : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨ x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 ∨ x.val = 8 ∨ x.val = 9 ∨ x.val = 10 ∨ x.val = 11 ∨ x.val = 12 ∨ x.val = 13 ∨ x.val = 14 ∨ x.val = 15 ∨ x.val = 16 ∨ x.val = 17 ∨ x.val = 18 := by omega
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18
  · rw [h0]
    exact image0 B raw rb pass
  · rw [h1]
    exact image1 B raw rb pass
  · rw [h2]
    exact image2 B raw rb pass
  · rw [h3]
    exact image3 B raw rb pass
  · rw [h4]
    exact image4 B raw rb pass
  · rw [h5]
    exact image5 B raw rb pass
  · rw [h6]
    exact image6 B raw rb pass
  · rw [h7]
    exact image7 B raw rb pass
  · rw [h8]
    exact image8 B raw rb pass
  · rw [h9]
    exact image9 B raw rb pass
  · rw [h10]
    exact image10 B raw rb pass
  · rw [h11]
    exact image11 B raw rb pass
  · rw [h12]
    exact image12 B raw rb pass
  · rw [h13]
    exact image13 B raw rb pass
  · rw [h14]
    exact image14 B raw rb pass
  · rw [h15]
    exact image15 B raw rb pass
  · rw [h16]
    exact image16 B raw rb pass
  · rw [h17]
    exact image17 B raw rb pass
  · rw [h18]
    exact image18 B raw rb pass


#print axioms all_images

end Fusion196.TransitionImages
