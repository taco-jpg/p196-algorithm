import HCHMark3Cone
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000

structure H3Node where
  row : Fin 45
  comp : Fin 223
  head : Fin 29
  out : Fin (223*29)
  mark : Bool
  deriving DecidableEq, Inhabited

def h3Nodes : List H3Node := [
  ⟨0,0,0,0,false⟩,
  ⟨1,2,2,90,false⟩,
  ⟨1,3,12,101,false⟩,
  ⟨1,3,12,188,false⟩,
  ⟨1,3,12,188,true⟩,
  ⟨1,18,2,653,false⟩,
  ⟨1,18,12,652,false⟩,
  ⟨1,18,12,652,true⟩,
  ⟨1,80,12,188,false⟩,
  ⟨1,80,12,188,true⟩,
  ⟨1,80,12,525,false⟩,
  ⟨1,80,12,536,false⟩,
  ⟨12,2,2,120,false⟩,
  ⟨12,3,12,101,false⟩,
  ⟨12,3,12,188,false⟩,
  ⟨12,3,12,188,true⟩,
  ⟨12,3,12,525,false⟩,
  ⟨12,3,12,536,false⟩,
  ⟨12,18,2,526,false⟩,
  ⟨12,18,12,188,false⟩,
  ⟨12,18,12,188,true⟩,
  ⟨12,18,12,525,false⟩,
  ⟨12,18,12,536,false⟩,
  ⟨12,80,12,623,false⟩,
  ⟨12,80,12,624,false⟩,
  ⟨12,80,12,652,false⟩,
  ⟨12,80,12,652,true⟩,
  ⟨23,21,12,101,false⟩,
  ⟨23,21,12,188,false⟩,
  ⟨23,21,12,188,true⟩,
  ⟨23,21,12,536,false⟩,
  ⟨23,79,12,188,false⟩,
  ⟨23,79,12,188,true⟩,
  ⟨23,79,12,525,false⟩,
  ⟨23,79,12,536,false⟩,
  ⟨34,21,12,101,false⟩,
  ⟨34,21,12,188,false⟩,
  ⟨34,21,12,188,true⟩,
  ⟨34,21,12,525,false⟩,
  ⟨34,21,12,536,false⟩,
  ⟨34,79,12,101,false⟩,
  ⟨34,79,12,102,false⟩,
  ⟨34,79,12,188,false⟩,
  ⟨34,79,12,188,true⟩,
  ⟨34,79,12,623,false⟩,
  ⟨34,79,12,624,false⟩,
  ⟨34,79,12,652,false⟩,
  ⟨34,79,12,652,true⟩]

/-- The proposed finite invariant is checked against every ORIGINAL
    Transition from every actual source view of each candidate node.
    Native row graph was only used to suggest nodes. -/
def H3StepGate (a : H3Node) : Prop :=
  ∀ s∈sourceViews a.row.val, ∀ q : Fin 19, ∀ b : Fin 2,
    Transition s q.val (nextState s q.val b.val) →
    compact.step a.comp q.val∈h3CompactAnc →
    fullHead29.step a.head q.val∈h3HeadAnc →
    ∃ t∈h3Nodes, nextState s q.val b.val∈sourceViews t.row.val ∧
      t.comp=compact.step a.comp q.val ∧
      t.head=fullHead29.step a.head q.val ∧
      t.out=fullProfile.step a.out (emit s q.val b.val) ∧
      t.mark=(a.mark || q.val==3)
instance (a : H3Node) : Decidable (H3StepGate a) := by unfold H3StepGate; infer_instance

def H3TerminalGate (a : H3Node) : Prop :=
  a.comp=3 → a.head=12 → a.mark=true →
  ∀ s∈sourceViews a.row.val, Terminal s (slotCenter 4) →
    fullProfile.run a.out (terminalExtra s (slotCenter 4)).toList=188 ∧
    terminalCenter s (slotCenter 4)=slotCenter 7
instance (a : H3Node) : Decidable (H3TerminalGate a) := by unfold H3TerminalGate; infer_instance

theorem h3_initial : (⟨0,0,0,0,false⟩ : H3Node)∈h3Nodes := by decide +kernel
theorem h3_terminal_all : ∀ a∈h3Nodes, H3TerminalGate a := by decide +kernel
#print axioms h3_initial
#print axioms h3_terminal_all
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
