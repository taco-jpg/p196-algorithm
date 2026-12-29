import H3AltCone
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000

structure H3ANode where
  row : Fin 45
  comp : Fin 223
  head : Fin 29
  out : Fin 223
  mark : Bool
  deriving DecidableEq, Inhabited

def h3aNodes : List H3ANode := [
  ⟨0,0,0,0,false⟩,
  ⟨1,2,2,3,false⟩,
  ⟨1,73,13,23,false⟩,
  ⟨1,73,13,81,false⟩,
  ⟨1,73,13,81,true⟩,
  ⟨1,74,13,81,false⟩,
  ⟨1,74,13,81,true⟩,
  ⟨1,74,13,82,false⟩,
  ⟨1,77,13,85,false⟩,
  ⟨1,155,13,84,false⟩,
  ⟨1,155,13,84,true⟩,
  ⟨1,156,13,81,false⟩,
  ⟨1,188,13,84,false⟩,
  ⟨12,2,2,4,false⟩,
  ⟨12,73,13,23,false⟩,
  ⟨12,73,13,81,false⟩,
  ⟨12,73,13,81,true⟩,
  ⟨12,73,13,82,false⟩,
  ⟨12,74,13,83,false⟩,
  ⟨12,74,13,84,false⟩,
  ⟨12,74,13,84,true⟩,
  ⟨12,77,13,83,false⟩,
  ⟨12,155,13,81,false⟩,
  ⟨12,155,13,81,true⟩,
  ⟨12,155,13,82,false⟩,
  ⟨12,156,13,85,false⟩,
  ⟨12,188,13,85,false⟩,
  ⟨23,19,13,23,false⟩,
  ⟨23,19,13,81,false⟩,
  ⟨23,19,13,81,true⟩,
  ⟨23,19,13,82,false⟩,
  ⟨23,20,13,24,false⟩,
  ⟨23,20,13,85,false⟩,
  ⟨23,76,13,81,false⟩,
  ⟨23,76,13,81,true⟩,
  ⟨23,76,13,82,false⟩,
  ⟨23,189,13,81,false⟩,
  ⟨23,200,13,85,false⟩,
  ⟨34,19,13,23,false⟩,
  ⟨34,19,13,81,false⟩,
  ⟨34,19,13,81,true⟩,
  ⟨34,19,13,82,false⟩,
  ⟨34,20,13,6,false⟩,
  ⟨34,76,13,23,false⟩,
  ⟨34,76,13,81,false⟩,
  ⟨34,76,13,81,true⟩,
  ⟨34,76,13,83,false⟩,
  ⟨34,76,13,84,false⟩,
  ⟨34,76,13,84,true⟩,
  ⟨34,189,13,85,false⟩,
  ⟨34,200,13,23,false⟩,
  ⟨34,200,13,83,false⟩]

/-- Direct ORIGINAL Transition invariant, not completeness of
    the exploratory native graph. Target observer is only compact. -/
def H3AStepGate (a : H3ANode) : Prop :=
  ∀ s∈sourceViews a.row.val, ∀ q : Fin 19, ∀ b : Fin 2,
    Transition s q.val (nextState s q.val b.val) →
    compact.step a.comp q.val∈h3aCompactAnc →
    fullHead29.step a.head q.val∈gapHeadAnc →
    ∃ t∈h3aNodes, nextState s q.val b.val∈sourceViews t.row.val ∧
      t.comp=compact.step a.comp q.val ∧
      t.head=fullHead29.step a.head q.val ∧
      t.out=compact.step a.out (emit s q.val b.val) ∧
      t.mark=(a.mark || q.val==3)
instance (a : H3ANode) : Decidable (H3AStepGate a) := by unfold H3AStepGate; infer_instance

def H3ATerminalGate (a : H3ANode) : Prop :=
  a.comp=73 → a.head=13 → a.mark=true →
  ∀ s∈sourceViews a.row.val, Terminal s (slotCenter 4) →
    compact.run a.out (terminalExtra s (slotCenter 4)).toList=81 ∧
    terminalCenter s (slotCenter 4)=slotCenter 7
instance (a : H3ANode) : Decidable (H3ATerminalGate a) := by unfold H3ATerminalGate; infer_instance

theorem h3a_initial : (⟨0,0,0,0,false⟩ : H3ANode)∈h3aNodes := by decide +kernel
theorem h3a_terminal_all : ∀ a∈h3aNodes, H3ATerminalGate a := by decide +kernel
#print axioms h3a_initial
#print axioms h3a_terminal_all
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
