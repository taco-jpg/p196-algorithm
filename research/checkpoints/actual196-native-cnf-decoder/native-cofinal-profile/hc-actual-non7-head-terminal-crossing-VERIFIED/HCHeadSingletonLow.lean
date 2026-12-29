import HCHeadSingletonCheck
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
def gcSingletonPath1 : Nat → List Word
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | 4 => []
  | 5 => []
  | 6 => [⟨[3],some 0⟩]
  | 7 => [⟨[3],some 4⟩]
  | 8 => [⟨[3],some 8⟩]
  | 9 => [⟨[3],some 12⟩,⟨[7],some 4⟩]
  | 10 => [⟨[3],some 16⟩,⟨[7],some 12⟩,⟨[15],some 4⟩,⟨[6,10],none⟩,⟨[13,1],none⟩,⟨[4,5],some 2⟩]
  | _ => []
theorem gcSingletonChecked1 : ∀ z : Fin 11,
    headLitPathCheck ⟨[1],slotCenter z.val⟩ (gcSingletonPath1 z.val)=true := by decide +kernel
#print axioms gcSingletonPath1
#print axioms gcSingletonChecked1
def gcSingletonPath2 : Nat → List Word
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | 4 => []
  | 5 => []
  | 6 => [⟨[5],some 0⟩]
  | 7 => [⟨[5],some 4⟩]
  | 8 => [⟨[5],some 8⟩]
  | 9 => [⟨[5],some 12⟩,⟨[11],some 4⟩,⟨[2,6],none⟩]
  | 10 => [⟨[5],some 16⟩,⟨[11],some 12⟩,⟨[2,5],none⟩]
  | _ => []
theorem gcSingletonChecked2 : ∀ z : Fin 11,
    headLitPathCheck ⟨[2],slotCenter z.val⟩ (gcSingletonPath2 z.val)=true := by decide +kernel
#print axioms gcSingletonPath2
#print axioms gcSingletonChecked2
def gcSingletonPath3 : Nat → List Word
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | 4 => []
  | 5 => []
  | 6 => [⟨[7],some 0⟩]
  | 7 => [⟨[7],some 4⟩]
  | 8 => [⟨[7],some 8⟩]
  | 9 => [⟨[7],some 12⟩,⟨[15],some 4⟩,⟨[6,10],none⟩,⟨[13,1],none⟩,⟨[4,5],some 2⟩]
  | 10 => [⟨[7],some 16⟩,⟨[15],some 12⟩,⟨[6,9],none⟩]
  | _ => []
theorem gcSingletonChecked3 : ∀ z : Fin 11,
    headLitPathCheck ⟨[3],slotCenter z.val⟩ (gcSingletonPath3 z.val)=true := by decide +kernel
#print axioms gcSingletonPath3
#print axioms gcSingletonChecked3
def gcSingletonPath4 : Nat → List Word
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | 4 => []
  | 5 => []
  | 6 => [⟨[9],some 0⟩]
  | 7 => [⟨[9],some 4⟩]
  | 8 => [⟨[9],some 8⟩]
  | 9 => [⟨[9],some 12⟩,⟨[10,2],none⟩,⟨[1,3],some 4⟩]
  | 10 => [⟨[9],some 16⟩,⟨[10,6],none⟩,⟨[1,7],some 12⟩,⟨[2,15],some 4⟩,⟨[5,10],some 10⟩,⟨[11,1],some 2⟩,⟨[2,3,3],none⟩]
  | _ => []
theorem gcSingletonChecked4 : ∀ z : Fin 11,
    headLitPathCheck ⟨[4],slotCenter z.val⟩ (gcSingletonPath4 z.val)=true := by decide +kernel
#print axioms gcSingletonPath4
#print axioms gcSingletonChecked4
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
