import P196.Automata.Actual196.FoldedDFA.AdjacentCounts.Orbit95

/-! An adjacent swap in a forced input can expose a noncommuting pair of transitions. -/
namespace Fusion196.AdjacentSwaps
open Agent107.FoldedTransducer Agent107.FoldedDFA Agent107.FoldedDFA.Encoding
open Agent104.DFASafety Agent104.DFASafety.FinitePrefixCertificate
open Fusion196.LocalCounts
set_option autoImplicit false

def adjacent (head : List Nat) (a b : Nat) (tail : Word) : Word :=
  ⟨head ++ a :: b :: tail.pairs, tail.center⟩

/-- A passing machine must distinguish the two orders already at the state
    reached just after reading the swapped letters. -/
theorem distinguish {N : Nat} (B : BooleanDFA N)
    (raw : Fin N → MonitorState → Bool) (rb : State → Fin N → Fin N → Bool)
    (pass : checkBooleanCertificate196 B raw rb = true)
    (head : List Nat) (a b : Nat) (tail : Word) (history : List Word)
    (ha : adjacent head a b tail ∈ (⟨[7], some 18⟩ : Word) :: to95)
    (hb : checkBadChain (adjacent head b a tail) history = true) :
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start head) a) b ≠
    B.toDFA.step (B.toDFA.step (B.toDFA.run B.toDFA.start head) b) a := by
  intro equal
  let I := of_boolean B raw rb pass
  have h := along I _ _ to95_check I.seed _ ha
  change B.toDFA.final (B.toDFA.run B.toDFA.start (head ++ a :: b :: tail.pairs))
    tail.center = true at h
  simp only [DFA.run_append, DFA.run_cons, equal] at h
  apply impossible I _ _ hb
  change B.toDFA.final (B.toDFA.run B.toDFA.start (head ++ b :: a :: tail.pairs))
    tail.center = true
  simpa only [DFA.run_append, DFA.run_cons] using h

def Commutes {N : Nat} (M : DFA N) (a b : Nat) : Prop :=
  ∀ q, M.step (M.step q a) b = M.step (M.step q b) a

theorem commutes_symm {N : Nat} {M : DFA N} {a b : Nat}
    (h : Commutes M a b) : Commutes M b a :=
  fun q => (h q).symm

#print axioms distinguish
end Fusion196.AdjacentSwaps
