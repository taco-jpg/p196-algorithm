import ProfileSpecialPaths
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
def profileFiberDefault : Array (Fin 4) := #[0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
def profileFiber (a : Fin 223) : List (Fin 4) := if a=6 then [1,2,3] else if a=22 then [1,3] else [profileFiberDefault[a.val]!]
def profileFiberCheck (a : Fin 223) (q : Fin 19) : Prop := ∀ b : Fin 4, b∈profileFiber a → min1.step b q.val∈profileFiber (compact.step a q.val)
instance decProfileFiberCheck (a : Fin 223) (q : Fin 19) : Decidable (profileFiberCheck a q) := inferInstanceAs (Decidable (∀ b : Fin 4, b∈profileFiber a → min1.step b q.val∈profileFiber (compact.step a q.val)))
theorem profile_fiber_init : min1.start∈profileFiber compact.start := by decide +kernel
#print axioms profile_fiber_init
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
