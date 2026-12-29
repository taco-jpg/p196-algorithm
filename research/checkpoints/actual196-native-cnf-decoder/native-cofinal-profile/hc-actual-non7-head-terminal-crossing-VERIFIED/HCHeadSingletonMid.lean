import HCHeadSingletonCheck
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 5000000
def gcSingletonPath5 : Nat → List Word
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | 4 => []
  | 5 => []
  | 6 => [⟨[11],some 0⟩]
  | 7 => [⟨[11],some 4⟩,⟨[2,6],none⟩]
  | 8 => [⟨[11],some 8⟩,⟨[2,10],none⟩,⟨[5,1],none⟩]
  | 9 => [⟨[11],some 12⟩,⟨[2,5],none⟩]
  | 10 => [⟨[11],some 16⟩,⟨[2,9],none⟩]
  | _ => []
theorem gcSingletonChecked5 : ∀ z : Fin 11,
    headLitPathCheck ⟨[5],slotCenter z.val⟩ (gcSingletonPath5 z.val)=true := by decide +kernel
#print axioms gcSingletonPath5
#print axioms gcSingletonChecked5
def gcSingletonPath6 : Nat → List Word
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | 4 => []
  | 5 => []
  | 6 => [⟨[13],some 0⟩,⟨[4,4],none⟩]
  | 7 => [⟨[13],some 4⟩,⟨[4,8],none⟩]
  | 8 => [⟨[13],some 8⟩,⟨[4,12],none⟩,⟨[9,5],none⟩]
  | 9 => [⟨[13],some 12⟩,⟨[4,7],none⟩]
  | 10 => [⟨[13],some 16⟩,⟨[4,11],none⟩,⟨[9,3],none⟩]
  | _ => []
theorem gcSingletonChecked6 : ∀ z : Fin 11,
    headLitPathCheck ⟨[6],slotCenter z.val⟩ (gcSingletonPath6 z.val)=true := by decide +kernel
#print axioms gcSingletonPath6
#print axioms gcSingletonChecked6
def gcSingletonPath9 : Nat → List Word
  | 0 => []
  | 1 => []
  | 2 => []
  | 3 => []
  | 4 => []
  | 5 => []
  | 6 => [⟨[10,0],none⟩,⟨[1,1],some 0⟩]
  | 7 => [⟨[10,2],none⟩,⟨[1,3],some 4⟩]
  | 8 => [⟨[10,4],none⟩,⟨[1,5],some 8⟩]
  | 9 => [⟨[10,6],none⟩,⟨[1,7],some 12⟩,⟨[2,15],some 4⟩,⟨[5,10],some 10⟩,⟨[11,1],some 2⟩,⟨[2,3,3],none⟩]
  | 10 => [⟨[10,8],none⟩,⟨[1,9],some 16⟩,⟨[3,9],some 12⟩,⟨[7,9],some 4⟩]
  | _ => []
theorem gcSingletonChecked9 : ∀ z : Fin 11,
    headLitPathCheck ⟨[9],slotCenter z.val⟩ (gcSingletonPath9 z.val)=true := by decide +kernel
#print axioms gcSingletonPath9
#print axioms gcSingletonChecked9
def gcSingletonPath10 : Nat → List Word
  | 0 => [⟨[1],some 2⟩]
  | 1 => [⟨[1,1],none⟩]
  | 2 => [⟨[1,3],none⟩]
  | 3 => [⟨[1,5],none⟩]
  | 4 => [⟨[1,7],none⟩]
  | 5 => [⟨[1,9],none⟩]
  | 6 => [⟨[1,2],none⟩]
  | 7 => [⟨[1,4],none⟩]
  | 8 => [⟨[1,6],none⟩]
  | 9 => [⟨[1,8],none⟩]
  | 10 => [⟨[1,10],none⟩,⟨[3,1],none⟩]
  | _ => []
theorem gcSingletonChecked10 : ∀ z : Fin 11,
    headLitPathCheck ⟨[10],slotCenter z.val⟩ (gcSingletonPath10 z.val)=true := by decide +kernel
#print axioms gcSingletonPath10
#print axioms gcSingletonChecked10
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
