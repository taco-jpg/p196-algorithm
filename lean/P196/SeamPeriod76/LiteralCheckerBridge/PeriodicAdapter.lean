import P196.SeamPeriod76.LiteralCheckerBridge.Adapter
import P196.ThreeLapSeamCycles.CycleLift.Target

namespace N76LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open MovingWall N76CycleLift
set_option Elab.async false

/-- Reuse the published phase reduction on the same source and target words.
This is a literal-interface adapter, not a new periodicity or return result. -/
theorem table_accept_iff_original_mod76 (t : Nat) (ht : t<456) (Q Z : List Nat) :
    Accept (tableFrame (t%76)) Q Z ↔
      mwedgeOK 10 (localEdge t Q Z) = true := by
  constructor
  · intro h
    have hQ := h.1
    exact (N76Fixture.localEdge_mod76 Q Z hQ t ht).mpr
      ((table_accept_iff_original (t%76) (Nat.mod_lt _ (by decide)) Q Z).mp h)
  · intro h
    have hQ := ((actual_accept_iff_original t ht Q Z).mpr h).1
    exact (table_accept_iff_original (t%76) (Nat.mod_lt _ (by decide)) Q Z).mpr
      ((N76Fixture.localEdge_mod76 Q Z hQ t ht).mp h)

/-- Three independently indexed laps, including the genuine 227-to-0 edge. -/
def LiteralFirst228 (Q : Nat → List Nat) : Prop :=
  ∀ t, t<228 → Accept (tableFrame (t%76))
    (Q (t%228)) (Q ((t+1)%228))

theorem literal_first228_iff_original (Q : Nat → List Nat) :
    LiteralFirst228 Q ↔ N228Construction.First228 Q := by
  constructor
  · intro h t ht
    exact (table_accept_iff_original_mod76 t (by omega) _ _).mp (h t ht)
  · intro h t ht
    exact (table_accept_iff_original_mod76 t (by omega) _ _).mpr (h t ht)

/-- Import the already published full-fixture consequence without a new
cycle argument. No accepted stream is constructed by this adapter. -/
theorem literal_first228_all456 (Q : Nat → List Nat) (h : LiteralFirst228 Q) :
    N228Construction.Target Q :=
  N228Construction.all456_from_first228 Q ((literal_first228_iff_original Q).mp h)

#print axioms table_accept_iff_original_mod76
#print axioms literal_first228_iff_original
#print axioms literal_first228_all456
end N76LiteralBridge
