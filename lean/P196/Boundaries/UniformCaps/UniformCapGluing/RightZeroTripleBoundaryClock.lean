import P196.Boundaries.UniformCaps.UniformCapGluing.RightZeroTripleBoundary

/-! Exact original rotation-zero clock for the two boundary clause families.
All228 phase positions are checked against the actual imported predicates and
literal frame data. Width17 instances retain the full Right228 assumption. -/
namespace N76RightZeroTripleBoundaryClock
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightZeroTripleBoundary
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def leadingPhases : List Nat := [0,2,6,8,12,14,18,20,24,26,32,36,38,42,44,48,50,54,56,62,66,72,74,78,80,84,86,90,92,96,102,104,108,110,114,116,120,122,126,128,132,134,138,140,146,150,152,156,158,162,164,168,170,176,180,186,188,192,194,198,200,204,206,210,216,218,222,224]
def trailingPhases : List Nat := [4,8,14,18,28,32,42,46,52,56,66,70,80,84,90,94,104,108,118,122,128,132,142,146,156,160,166,170,180,184,194,198,204,208,218,222]

theorem leading_phases_exact : ∀ t : Fin 228,
    t.val ∈ leadingPhases ↔
      Six.high t=true ∧ Six.moving t=false ∧ sixValue 0 t.val≤8 := by
  decide +kernel

theorem trailing_phases_exact : ∀ t : Fin 228,
    t.val ∈ trailingPhases ↔
      Six.high t=true ∧ Six.moving t=false ∧
        (tableFrame (t.val%76)).highIn=0 := by
  decide +kernel

theorem boundary_phase_counts :
    leadingPhases.length=68 ∧ trailingPhases.length=36 := by
  decide +kernel

theorem right228_leading_boundary_instance
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228, (R p).length=17)
    (t : Fin 228) (ht : t.val ∈ leadingPhases) :
    leadingZeroTripleClause R t=true := by
  have hp := (leading_phases_exact t).mp ht
  apply right228_leading_zero_triple_clause R 0 h t hp.1 hp.2.1
  · intro p
    have hh := hw p
    omega
  · exact hp.2.2

theorem right228_trailing_boundary_instance
    (R : Nat → List Nat) (h : Right228 R 0)
    (hw : ∀ p : Fin 228, (R p).length=17)
    (t : Fin 228) (ht : t.val ∈ trailingPhases) :
    trailingZeroTripleClause R t 13=true := by
  have hp := (trailing_phases_exact t).mp ht
  apply right228_trailing_zero_triple_clause R 0 h t 13 hp.1 hp.2.1
  · intro p
    have hh := hw p
    omega
  · exact hw t
  · exact hp.2.2

#print axioms leading_phases_exact
#print axioms trailing_phases_exact
#print axioms boundary_phase_counts
#print axioms right228_leading_boundary_instance
#print axioms right228_trailing_boundary_instance
end N76RightZeroTripleBoundaryClock
