import P196.SpatialFourRigidity.LeftStream
import P196.SpatialFourRigidity.PhysicalCore
import P196.SpatialFourRigidity.ConeCore
import P196.SpatialFourRigidity.Geometry

/-! Pending one-sided assembly of the existing spatial-four extension,
the actual LEFT column laws, and the exact finite moving cone.
No RIGHT acceptance or First228 premise is introduced. -/
namespace SpatialFourRigidity.LeftOnly
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open N228SpatialFourBulk N76LiteralBridge
open N152CarrySeparation N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PeriodicCapGluing.SpatialFour

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Pending all-width, all-cut LEFT obstruction. Every one of the original
228 physical LEFT edges, including227 to0, remains in the sole cap premise. -/
theorem no_left_cap (P : Nat → List Nat) (s : Nat)
    (hL : LeftCaps228 P s) : False := by
  let L := (P 0).length
  let m := L+1
  let n := 212*m+20
  let Q := leftSeam (extendLeft P s n) (s+n)
  have hLe := leftCaps228_extend P s n hL
  have hleftWidth : ∀ t, n≤(extendLeft P s n (t%228)).length := by
    intro t
    rw [extendLeft_length]
    omega
  have hphysical : PhysicalCore.ColumnLaws Q n :=
    left_column_laws (extendLeft P s n) (s+n) n hLe hleftWidth
  have hpred : ConeCore.PredecessorRule Q n (s+3*L) := by
    intro t c hc ho hb
    exact PhysicalCore.physical_predecessor Q hphysical (s+3*L) t c
      hphysical.width hc ho hb
  apply ConeCore.no_long_spatial_four Q n (s+3*L) m hpred (by dsimp [n]; omega)
  intro t ht
  have hlen : (P (t%228)).length=L :=
    left_width P s hL _ (Nat.mod_lt _ (by decide))
  have hd : displacement t≤140*m+9 := by unfold displacement; omega
  constructor
  · apply pumped_read P (fun _ => []) s n L t (212*m+13) hlen
    · dsimp [m] at *; omega
    · dsimp [n]; omega
  · apply pumped_read P (fun _ => []) s n L t (212*m+14) hlen
    · dsimp [m] at *; omega
    · dsimp [n]; omega

#print axioms no_left_cap
end SpatialFourRigidity.LeftOnly
