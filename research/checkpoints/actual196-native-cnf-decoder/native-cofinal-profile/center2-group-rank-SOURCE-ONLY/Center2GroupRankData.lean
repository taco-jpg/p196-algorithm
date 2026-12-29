import Center2PhysicalEligible
import Center2GraphMixedExact
import Center2GraphFullExact
import Center2GroupRankValues
import Center2GroupWitnessData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
def center2WitNode (x : FinalCell (223*145)) : Fin Center2GraphMixedCount := ⟨(center2Wit x).2.1%Center2GraphMixedCount,Nat.mod_lt _ (by decide)⟩
def center2WitExtra (x : FinalCell (223*145)) := (center2Wit x).2.2.1
def center2WitSlot (x : FinalCell (223*145)) : Fin 11 := ⟨(center2Wit x).2.2.2%11,Nat.mod_lt _ (by decide)⟩
def center2WitRow (x : FinalCell (223*145)) : FinishRow := ⟨center2WitExtra x,(center2WitSlot x).val⟩
def center2MixedTarget (x : FinalCell (223*145)) : FinalCell 223 := (compact.run (center2GraphMixedNode (center2WitNode x)).2.2 (center2WitExtra x).toList,center2WitSlot x)
def center2FreeUnique (a : Fin 223) (b : Fin 145) (z : Fin 11) : Bool := (center2Fiber a).all (fun b' => if Center2Eligible a b' z then decide (b'=b) else true)
def C2FreeEvidence (a : Fin 223) (b : Fin 145) (z : Fin 11) : Prop :=
  rankCell (a,z)<rankLimit ∧ allowed compact (a,z)=true ∧ center2FreeUnique a b z=true ∧ center2GR (witTarget (a,z))<center2GR (a,z)
instance decC2FreeEvidence (a : Fin 223) (b : Fin 145) (z : Fin 11) : Decidable (C2FreeEvidence a b z) := inferInstanceAs (Decidable (rankCell (a,z)<rankLimit ∧ allowed compact (a,z)=true ∧ center2FreeUnique a b z=true ∧ center2GR (witTarget (a,z))<center2GR (a,z)))
def C2MixedEvidence (x : FinalCell (223*145)) (bound : Nat) : Prop :=
  center2GraphMixedMarked (center2WitNode x)=true ∧ (center2GraphMixedNode (center2WitNode x)).2.1=x.1 ∧ center2WitRow x∈finishRows (center2GraphMixedNode (center2WitNode x)).1.val x.2.val ∧ center2GR (center2MixedTarget x)<bound
instance decC2MixedEvidence (x : FinalCell (223*145)) (bound : Nat) : Decidable (C2MixedEvidence x bound) := inferInstanceAs (Decidable (center2GraphMixedMarked (center2WitNode x)=true ∧ (center2GraphMixedNode (center2WitNode x)).2.1=x.1 ∧ center2WitRow x∈finishRows (center2GraphMixedNode (center2WitNode x)).1.val x.2.val ∧ center2GR (center2MixedTarget x)<bound))
def center2SpecialSource : FinalCell (223*145) := (pack (22:Fin 223) (117:Fin 145),0)
def center2SpecialMid : FinalCell (223*145) := (pack (96:Fin 223) (133:Fin 145),0)
def C2Evidence (a : Fin 223) (b : Fin 145) (z : Fin 11) : Prop :=
  ¬ Center2Eligible a b z ∨ allowed compact (a,z)=false ∨ (pack a b,z)=center2SpecialSource ∨
    (if (center2Wit (pack a b,z)).1=1 then C2FreeEvidence a b z else C2MixedEvidence (pack a b,z) (center2GR (a,z)))
instance decC2Evidence (a : Fin 223) (b : Fin 145) (z : Fin 11) : Decidable (C2Evidence a b z) := inferInstanceAs (Decidable (¬ Center2Eligible a b z ∨ allowed compact (a,z)=false ∨ (pack a b,z)=center2SpecialSource ∨ (if (center2Wit (pack a b,z)).1=1 then C2FreeEvidence a b z else C2MixedEvidence (pack a b,z) (center2GR (a,z)))))
def center2GroupCheck (a : Fin 223) (z : Fin 11) : Prop := center2GR (a,z)<Center2GroupLimit ∧ (center2Fiber a).all (fun b => decide (C2Evidence a b z))=true
instance decCenter2GroupCheck (a : Fin 223) (z : Fin 11) : Decidable (center2GroupCheck a z) := inferInstanceAs (Decidable (center2GR (a,z)<Center2GroupLimit ∧ (center2Fiber a).all (fun b => decide (C2Evidence a b z))=true))
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
