import P196.PeriodicCapReturn.LeftRetainedPrefix

/-! The LEFT retained-prefix relation uses only unchanged physical boundary
fields. Its finite edge relation is independent of the resetting bulk word.
This does not identify actual caps or their omitted suffix witnesses. -/
namespace PeriodicCapReturn.LeftRetainedPrefix
open N76LiteralBridge PeriodicCapGluing
set_option autoImplicit false
set_option Elab.async false

/-- All fields read by Edge are copied unchanged into a LEFT cap frame. -/
theorem edge_iff_table (W : Nat → ResetTile) (t : Nat) (A B : List Nat) :
    Edge (ResetTiles.leftFrameAt W t) A B ↔
      Edge (tableFrame (t%76)) A B := by
  rfl

/-- This is equality of the necessary finite relations, not an equivalence
between the existence of original caps for different bulk words. -/
theorem cycle_iff_table (period n : Nat) (W : Nat → ResetTile)
    (p : Nat → List Nat) :
    Cycle period n (ResetTiles.leftFrameAt W) p ↔
      Cycle period n (fun t=>tableFrame (t%76)) p := by
  rfl

theorem table_cycle_of_left_caps (period n : Nat) (W : Nat → ResetTile)
    (hW : ∀ t, (W t).word.length=(W (t+1)).word.length)
    (P : Nat → List Nat) (hw : n+1≤(P 0).length)
    (h : LeftCaps period W P) :
    Cycle period n (fun t=>tableFrame (t%76)) (capPrefixes n P) :=
  (cycle_iff_table period n W (capPrefixes n P)).mp
    (cycle_of_left_caps period n W hW P hw h)

/-- One shared physical-clock prefix domain is necessary for all three
spatial cuts. Every original cap row and the683-to0 edge remain separate. -/
theorem spatial_table_cycle684 (n s : Nat) (P : Nat → List Nat)
    (hw : n+1≤(P 0).length)
    (h : LeftCaps 684 (fun t=>N228SpatialThreeBulk.tile t s) P) :
    Cycle 684 n (fun t=>tableFrame (t%76)) (capPrefixes n P) :=
  table_cycle_of_left_caps 684 n (fun t=>N228SpatialThreeBulk.tile t s)
    (fun _=>rfl) P hw h

#print axioms edge_iff_table
#print axioms cycle_iff_table
#print axioms table_cycle_of_left_caps
#print axioms spatial_table_cycle684
end PeriodicCapReturn.LeftRetainedPrefix
