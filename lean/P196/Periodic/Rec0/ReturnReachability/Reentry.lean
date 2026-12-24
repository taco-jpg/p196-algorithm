import P196.Periodic.Rec0.ReturnReachability.Phase

/-! A complete finite counterexample to one-step backward preservation
of the protected-template class. This is not a complete returned orbit.
The inverse carry relation is prior work (AgentN26BinaryEmitterGate). -/
namespace P8ReturnReachability.Reentry
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def sourceHalf : List Nat :=
  [4,6,4,15,2,11,3,3,2,7,3,14,3,18,8,9,10,0,11,2,
   7,3,15,1,13,12,4,7,16,7,14,6,15,16,3,13,16,16,2,
   14,5,5,3,4,7,18,5,4,5,5,4,16,10,3,3,3,17,6,3]

def source : List Nat :=
  sourceHalf ++ [0] ++ sourceHalf.reverse

theorem source_bounded :
    source.all (fun v => decide (v ≤ 18)) = true := by
  decide +kernel

theorem source_symmetric :
    source.reverse = source := by
  decide +kernel

theorem recovered_raw_step :
    wordStep source = template 7 1 [0] := by
  decide +kernel

theorem source_not_protected (t : Fin 8) (q : Nat) (D : List Nat) :
    source ≠ template t q D := by
  intro h
  have hp := congrArg (fun P : List Nat => P.take 2) h
  have hs : source.take 2 = [4,6] := by
    decide +kernel
  dsimp only at hp
  rw [hs, P8ReturnReachability.template_take_two] at hp
  have hf : ∀ t : Fin 8, (cap t).take 2 ≠ [4,6] := by
    decide +kernel
  exact hf t hp.symm

#print axioms source_bounded
#print axioms source_symmetric
#print axioms recovered_raw_step
#print axioms source_not_protected
end P8ReturnReachability.Reentry
