import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data00
import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data01
import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data02
import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data03
import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data04
import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data05
import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data06
import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data07
import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data08
import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data09
import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data10
import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data11
import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data12
import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data13
import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data14
import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data15
import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data16
import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data17
import P196.Automata.Actual196.FoldedDFA.TransitionActions.Data18

/-! Generated certificates for the stated transition-action inequalities. -/
namespace Fusion196.TransitionActions
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety
open Fusion196.LocalCounts
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0

def certificates : List Certificate :=
  witnesses0 ++ witnesses1 ++ witnesses2 ++ witnesses3 ++ witnesses4 ++ witnesses5 ++ witnesses6 ++ witnesses7 ++ witnesses8 ++ witnesses9 ++ witnesses10 ++ witnesses11 ++ witnesses12 ++ witnesses13 ++ witnesses14 ++ witnesses15 ++ witnesses16 ++ witnesses17 ++ witnesses18

theorem certificates_valid : certificates.all Certificate.valid = true := by
  simp only [certificates, List.all_append,
    verified0, verified1, verified2, verified3, verified4, verified5, verified6, verified7, verified8, verified9, verified10, verified11, verified12, verified13, verified14, verified15, verified16, verified17, verified18, Bool.and_self]

def keys : List (List Nat × List Nat) := certificates.map Certificate.key

theorem distinct_key : ∀ a b : Fin 19, a.val < b.val → ([a.val],[b.val]) ∈ keys := by
  decide +kernel

theorem square_key : ∀ a : Fin 19, ([a.val],[a.val,a.val]) ∈ keys := by
  decide +kernel

/-- At least one state distinguishes the action of any two different letters. -/
theorem all_letters_distinct {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) (a b : Fin 19)
    (hne : a ≠ b) : (fun q => B.toDFA.step q a.val) ≠ fun q => B.toDFA.step q b.val := by
  intro eq
  have reject : ∀ key ∈ keys, ¬ SameAction B.toDFA key.1 key.2 :=
    row_sound _ (of_boolean B raw rb pass) certificates certificates_valid
  have hv : a.val ≠ b.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hv with hab | hba
  · exact reject _ (distinct_key a b hab) (fun q => congrFun eq q)
  · exact reject _ (distinct_key b a hba) (fun q => congrFun eq.symm q)

/-- Every letter acts non-idempotently somewhere. The statement includes letter 18. -/
theorem no_letter_idempotent {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true) (a : Fin 19) :
    ¬ ∀ q, B.toDFA.step (B.toDFA.step q a.val) a.val = B.toDFA.step q a.val := by
  intro eq
  exact row_sound _ (of_boolean B raw rb pass) certificates certificates_valid _
    (square_key a) (fun q => (eq q).symm)

#print axioms all_letters_distinct
#print axioms no_letter_idempotent

end Fusion196.TransitionActions
