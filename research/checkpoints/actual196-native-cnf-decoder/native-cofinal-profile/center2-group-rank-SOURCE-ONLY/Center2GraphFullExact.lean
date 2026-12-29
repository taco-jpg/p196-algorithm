import Center2GraphFullChecks1
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem center2GraphFull_check : ∀ (i : Fin Center2GraphFullCount), center2GraphFullReachCheck i ∧ center2GraphFullPredCheck i := by
  intro i
  have hbound : i.val<7 := i.isLt
  have hh : i.val-0<7 := by omega
  have he : (⟨(i.val-0)+0,by change (i.val-0)+0<7; omega⟩ : Fin Center2GraphFullCount)=i := Fin.ext (by change i.val-0+0=i.val; omega)
  simpa only [he] using (center2GraphFull_check_chunk0 ⟨i.val-0,hh⟩)
#print axioms center2GraphFull_check
def center2GraphFullCert : MixedGraphCert center2Profile center2Profile Center2GraphFullCount where
  pos := by decide
  node := center2GraphFullNode
  parent := center2GraphFullParent
  mark := center2GraphFullMarked
  pred := center2GraphFullPred
  origin := center2GraphFull_origin
  reach i := (center2GraphFull_check i).1
  cofinal i := (center2GraphFull_check i).2
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
