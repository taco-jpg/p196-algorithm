import P196.UniformSixRelaxationProbe.First228NormalizedLocalFilters

/-!
Compose the exact local necessities with the earlier conditional
four-history entry theorem. The separate normalized-filter premise is
discharged. The original finite table certificate, actual visible
return, uniform right tail, and strengthened origin margin remain.
This source supplies no First228 witness or original196 entrance.
-/
namespace UniformSixRelaxationProbe.First228FourHistoryEntry

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open StationaryTripleCycle
open SavedFiveHistorySeedCoverage
open FiniteNormalizedFourHistoryEntry

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Same actual First228 five-window, with no separate local-filter premise. -/
theorem first228_four_visible_return_retained_edge
    (D : Tables) (cert : FourCertificate D)
    (Q : Nat → List Nat) (hQ : First228 Q)
    (rotation start N K q : Nat) (hN : 0<N) (hperiod : 6 ∣ N)
    (hK : K+5<(Q 0).length)
    (ho : ∀ j, j≤N → origin (start+j)+3≤K)
    (hu : ∀ j, j<N →
      Fields.column (edge228 Q) (start+j) (K+3)=sixValue rotation (start+j) ∧
      Fields.column (edge228 Q) (start+j) (K+4)=sixValue rotation (start+j))
    (hterminalUniform :
      Fields.column (edge228 Q) (start+N) (K+3)=sixValue rotation (start+N))
    (hw : Fields.column (edge228 Q) (start+N) K=Fields.column (edge228 Q) start K)
    (hz : Fields.column (edge228 Q) (start+N) (K+1)=Fields.column (edge228 Q) start (K+1))
    (hx : Fields.column (edge228 Q) (start+N) (K+2)=Fields.column (edge228 Q) start (K+2))
    (hb : Fields.inlet (edge228 Q) (start+N) K=Fields.inlet (edge228 Q) start K)
    (hq : q+4≤N) :
    ∃ w : Five,
      codeFive w=observedFive (edge228 Q) rotation (start+q) K ∧ RetainedFourEdge D w := by
  have hmargin : ∀ u, start+q≤u → u≤start+q+4 → origin u+3≤K := by
    intro u hu0 hu1
    have hsub : start+(u-start)=u := by omega
    have hh := ho (u-start) (by omega)
    rw [hsub] at hh
    exact hh
  have huniform : ∀ u, start+q≤u → u≤start+q+4 →
      Fields.column (edge228 Q) u (K+3)=sixValue rotation u := by
    intro u hu0 hu1
    have hsub : start+(u-start)=u := by omega
    by_cases hj : u-start<N
    · have hh := (hu (u-start) hj).1
      rw [hsub] at hh
      exact hh
    · have he : u=start+N := by omega
      simpa only [he] using hterminalUniform
  have filters := First228NormalizedLocalFilters.first228_normalized_necessary_filters
    Q hQ rotation (start+q) K hK hmargin huniform
  exact first228_four_visible_return_supported_edge D cert Q hQ
    rotation start N K q hN hperiod hK
    (by intro j hj; have hh := ho j (by omega); omega)
    (by have hh := ho N (Nat.le_refl N); omega)
    hu hterminalUniform hw hz hx hb hq filters

#print axioms first228_four_visible_return_retained_edge
end UniformSixRelaxationProbe.First228FourHistoryEntry
