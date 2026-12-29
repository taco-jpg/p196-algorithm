import HCParikhLowArcs
import HCParikhHighArcs
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000
set_option maxHeartbeats 5000000

def parikhSymbolIn (q : Nat) : List Nat :=
  if q<10 then [q,0] else [0,q,0,0]
def parikhSymbolOut (q : Nat) : List Nat :=
  if q<10 then [2*q,0] else [1,2*(q-10),1,0]

theorem parikh_all_symbol_loop (q : Nat) (hq : 0<q) (h19 : q<19)
    {xs ys : List Nat}
    (ht : MixedTrace hcProfile center2Profile parikhC2 xs ys) :
    MixedTrace hcProfile center2Profile parikhC2 (xs++parikhSymbolIn q) (ys++parikhSymbolOut q) := by
  by_cases h : q<10
  · let j : Fin 9 := ⟨q-1,by omega⟩
    have hj : j.val+1=q := by dsimp [j]; omega
    have ht' := mixed_trace_more hcProfile center2Profile
      (mixed_trace_more hcProfile center2Profile ht (parikh_low_out_all j))
      (parikh_low_back_all j)
    simpa only [hj,parikhSymbolIn,parikhSymbolOut,if_pos h,List.append_assoc] using ht'
  · let j : Fin 9 := ⟨q-10,by omega⟩
    have hj : j.val+10=q := by dsimp [j]; omega
    have ht' := mixed_trace_more hcProfile center2Profile
      (mixed_trace_more hcProfile center2Profile
        (mixed_trace_more hcProfile center2Profile
          (mixed_trace_more hcProfile center2Profile ht parikh_high_first)
          (parikh_high_out_all j))
        (parikh_high_mid_all j))
      parikh_high_last
    simpa only [hj,parikhSymbolIn,parikhSymbolOut,if_neg h,List.append_assoc,j] using ht'


#print axioms parikh_all_symbol_loop
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
