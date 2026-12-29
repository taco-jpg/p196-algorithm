import Head1PhysicalEligible
import HybridMixedExact
import HybridFullExact
import HybridProfileRankValues
import HybridProfileWitnessData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
def fullWitMixedNode (x : FinalCell (223*29)) : Fin HybridMixedCount := ⟨(fullWit x).2.1%HybridMixedCount,Nat.mod_lt _ (by decide)⟩
def fullWitFullNode (x : FinalCell (223*29)) : Fin HybridFullCount := ⟨(fullWit x).2.1%HybridFullCount,Nat.mod_lt _ (by decide)⟩
def fullWitExtra (x : FinalCell (223*29)) := (fullWit x).2.2.1
def fullWitSlot (x : FinalCell (223*29)) : Fin 11 := ⟨(fullWit x).2.2.2%11,Nat.mod_lt _ (by decide)⟩
def fullWitRow (x : FinalCell (223*29)) : FinishRow := ⟨fullWitExtra x,(fullWitSlot x).val⟩
def fullMixedTarget (x : FinalCell (223*29)) : FinalCell 223 := (compact.run (hybridMixedNode (fullWitMixedNode x)).2.2 (fullWitExtra x).toList,fullWitSlot x)
def fullFullTarget (x : FinalCell (223*29)) : FinalCell (223*29) := (fullProfile.run (hybridFullNode (fullWitFullNode x)).2.2 (fullWitExtra x).toList,fullWitSlot x)
def fullFreeUnique (a : Fin 223) (b : Fin 29) (z : Fin 11) : Bool := (fullFiber a).all (fun b' => if FullEligible a b' z then decide (b'=b) else true)
def FullFreeEvidence (a : Fin 223) (b : Fin 29) (z : Fin 11) : Prop :=
  rankCell (a,z)<rankLimit ∧ allowed compact (a,z)=true ∧ fullFreeUnique a b z=true ∧ fullGR (witTarget (a,z))<fullIR (pack a b,z)
instance decFullFreeEvidence (a : Fin 223) (b : Fin 29) (z : Fin 11) : Decidable (FullFreeEvidence a b z) := inferInstanceAs (Decidable (rankCell (a,z)<rankLimit ∧ allowed compact (a,z)=true ∧ fullFreeUnique a b z=true ∧ fullGR (witTarget (a,z))<fullIR (pack a b,z)))
def FullMixedEvidence (x : FinalCell (223*29)) : Prop :=
  hybridMixedMarked (fullWitMixedNode x)=true ∧ (hybridMixedNode (fullWitMixedNode x)).2.1=x.1 ∧ fullWitRow x∈finishRows (hybridMixedNode (fullWitMixedNode x)).1.val x.2.val ∧ fullGR (fullMixedTarget x)<fullIR x
instance decFullMixedEvidence (x : FinalCell (223*29)) : Decidable (FullMixedEvidence x) := inferInstanceAs (Decidable (hybridMixedMarked (fullWitMixedNode x)=true ∧ (hybridMixedNode (fullWitMixedNode x)).2.1=x.1 ∧ fullWitRow x∈finishRows (hybridMixedNode (fullWitMixedNode x)).1.val x.2.val ∧ fullGR (fullMixedTarget x)<fullIR x))
def FullFullEvidence (x : FinalCell (223*29)) : Prop :=
  hybridFullMarked (fullWitFullNode x)=true ∧ (hybridFullNode (fullWitFullNode x)).2.1=x.1 ∧ fullWitRow x∈finishRows (hybridFullNode (fullWitFullNode x)).1.val x.2.val ∧ fullIR (fullFullTarget x)<fullIR x
instance decFullFullEvidence (x : FinalCell (223*29)) : Decidable (FullFullEvidence x) := inferInstanceAs (Decidable (hybridFullMarked (fullWitFullNode x)=true ∧ (hybridFullNode (fullWitFullNode x)).2.1=x.1 ∧ fullWitRow x∈finishRows (hybridFullNode (fullWitFullNode x)).1.val x.2.val ∧ fullIR (fullFullTarget x)<fullIR x))
def FullIndividualEvidence (a : Fin 223) (b : Fin 29) (z : Fin 11) : Prop :=
  ¬ FullEligible a b z ∨ (fullIR (pack a b,z)<FullHybridLimit ∧ (allowed fullProfile (pack a b,z)=false ∨
    if (fullWit (pack a b,z)).1=1 then FullFreeEvidence a b z else if (fullWit (pack a b,z)).1=2 then FullMixedEvidence (pack a b,z) else FullFullEvidence (pack a b,z)))
instance decFullIndividualEvidence (a : Fin 223) (b : Fin 29) (z : Fin 11) : Decidable (FullIndividualEvidence a b z) := inferInstanceAs (Decidable (¬ FullEligible a b z ∨ (fullIR (pack a b,z)<FullHybridLimit ∧ (allowed fullProfile (pack a b,z)=false ∨ if (fullWit (pack a b,z)).1=1 then FullFreeEvidence a b z else if (fullWit (pack a b,z)).1=2 then FullMixedEvidence (pack a b,z) else FullFullEvidence (pack a b,z)))))
def fullIndividualCheck (a : Fin 223) (z : Fin 11) : Bool := (fullFiber a).all (fun b => decide (FullIndividualEvidence a b z))
def fullGroupMembersCheck (a : Fin 223) (z : Fin 11) : Bool := (fullFiber a).all (fun b => if FullEligible a b z then decide (fullIR (pack a b,z)<fullGR (a,z)) else true)
def FullGroupEvidence (a : Fin 223) (z : Fin 11) : Prop := fullGR (a,z)<FullHybridLimit ∧ (allowed compact (a,z)=false ∨ fullGroupMembersCheck a z=true)
instance decFullGroupEvidence (a : Fin 223) (z : Fin 11) : Decidable (FullGroupEvidence a z) := inferInstanceAs (Decidable (fullGR (a,z)<FullHybridLimit ∧ (allowed compact (a,z)=false ∨ fullGroupMembersCheck a z=true)))
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
