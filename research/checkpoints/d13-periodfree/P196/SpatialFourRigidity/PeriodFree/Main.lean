import P196.SpatialFourRigidity.PeriodFree.Left
import P196.SpatialFourRigidity.PeriodFree.Physical
import P196.SpatialFourRigidity.PeriodFree.Cone

/-! Finite actual LEFT-chain obstruction for the established spatial-four bulk.
The chain has independent adjacent cap rows and no return premise. Its width
is derived from accepted edges. No further edge is needed from the final row.
This assembly is a draft until strict compilation and official replay pass. -/
namespace SpatialFourRigidity.PeriodFree.Main
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N228SpatialFourBulk PeriodicCapGluing.SpatialFour

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The actual complete LEFT predicate cannot persist this long, at any cut
or initial width. The final target row is independent of the initial row. -/
theorem no_left_chain (P : Nat → List Nat) (s : Nat)
    (h : Left.Chain P s (1064*(P 0).length+1136)) : False := by
  let L := (P 0).length
  let m := L+1
  let n := 212*m+20
  have horizon : 1064*(P 0).length+1136=1064*m+72 := by
    dsimp [m,L]
    omega
  rw [horizon] at h
  let E := Left.edges (extendLeft P s n) (s+n)
  have hphysical : Fields.Laws E n (1064*m+72) :=
    Left.pumped_laws P s (1064*m+72) n h
  have hpred : Cone.PredecessorRule (Fields.column E) n (s+3*L) (1064*m+72) := by
    intro t c hT hc ho hb
    exact Physical.physical_predecessor E hphysical (s+3*L) t c hT hc ho hb
  refine Cone.no_long_spatial_four (Fields.column E) n (s+3*L) m hpred
    (by dsimp [n]; omega) ?_ ?_
  · intro t ht
    have hlen : (P t).length=L :=
      Left.chain_width P s (1064*m+72) h t ht
    have hd : displacement t≤140*m+9 := by unfold displacement; omega
    constructor
    · apply Left.pumped_read P s n L t (212*m+13) hlen
      · dsimp [m] at *; omega
      · dsimp [n]; omega
    · apply Left.pumped_read P s n L t (212*m+14) hlen
      · dsimp [m] at *; omega
      · dsimp [n]; omega
  · exact Left.outer_thirteen (extendLeft P s n) (s+n) m

/-- An infinite direct-time LEFT trajectory would contain the forbidden
finite prefix; no periodicity of the cap rows is assumed. -/
theorem no_infinite_left_chain (P : Nat → List Nat) (s : Nat)
    (h : ∀ t, Accept (leftFrameAt t s)
      (P t++N228SpatialFourBulk.word t s)
      (P (t+1)++N228SpatialFourBulk.word (t+1) s)) : False := by
  exact no_left_chain P s (fun t _ => h t)

#print axioms no_left_chain
#print axioms no_infinite_left_chain
end SpatialFourRigidity.PeriodFree.Main
