import P196.UniformSixRelaxationProbe.FiniteElevenSixteenMaskProjection
import P196.UniformSixRelaxationProbe.SharedPredecessorSixLinked

/-! Necessary linked support on the SAME three finite physical columns.
Both inward layers remain inside the linked existential scope. The combined
contract retains every prior mask. No graph coverage or converse follows. -/
namespace UniformSixRelaxationProbe.FiniteLinkedMaskProjection
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open UniformSixRelaxationProbe.FiniteNewMaskProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def LinkedSixMask (A L H : Nat → Nat → Nat) : Prop :=
  ∀ j, j<3 →
    SharedPredecessorSixLinked.Supported
      (A 0 j) (A 1 j) (A 2 j) (A 3 j) (A 4 j) (A 5 j)
      (L 0 j) (L 1 j) (L 2 j) (L 3 j) (L 4 j)
      (H 0 j) (H 1 j) (H 2 j) (H 3 j) (H 4 j)

def LinkedElevenSixteenNinthMasks (A L H : Nat → Nat → Nat) : Prop :=
  FiniteElevenSixteenMaskProjection.ElevenSixteenNinthMasks A L H ∧
    LinkedSixMask A L H

/-- Target row five supplies only its coefficient and may equal T. -/
theorem fields_linked_mask {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+5≤T) (hK : K+5<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+4≤K) :
    LinkedSixMask (coefficients E t K) (lowPorts E t K)
      (highPorts E t K) := by
  intro j hj
  have hc : K+j+1+2<M := by omega
  have ho' : ∀ u, t≤u → u≤t+5 → origin u+5≤K+j+1 := by
    intro u htu hut
    have hu := ho u htu hut
    omega
  have hs := SharedPredecessorSixLinked.fields_supported
    E h t (K+j+1) ht hc heven ho'
  have hcol : K+j+1-1=K+j := by omega
  rw [hcol] at hs
  simpa only [coefficients,lowPorts,highPorts,Nat.add_zero] using hs

theorem first228_linked_mask
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+4≤K) :
    LinkedSixMask (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) (highPorts (edge228 Q) t K) := by
  exact fields_linked_mask (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+5)) t K
    (Nat.le_refl _) hK heven ho

theorem fields_linked_sixteen_ninth_masks {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+8≤T) (hK : K+5<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+6≤K) :
    LinkedElevenSixteenNinthMasks (coefficients E t K) (lowPorts E t K)
      (highPorts E t K) := by
  have ho5 : ∀ u, t≤u → u≤t+5 → origin u+4≤K := by
    intro u htu hut
    have hu := ho u htu (by omega)
    omega
  exact ⟨FiniteElevenSixteenMaskProjection.fields_eleven_sixteen_ninth_masks
    E h t K ht hK heven ho,
    fields_linked_mask E h t K (by omega) hK heven ho5⟩

theorem first228_linked_sixteen_ninth_masks
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+6≤K) :
    LinkedElevenSixteenNinthMasks (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) (highPorts (edge228 Q) t K) := by
  exact fields_linked_sixteen_ninth_masks (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+8)) t K
    (Nat.le_refl _) hK heven ho

#print axioms fields_linked_mask
#print axioms first228_linked_mask
#print axioms fields_linked_sixteen_ninth_masks
#print axioms first228_linked_sixteen_ninth_masks
end UniformSixRelaxationProbe.FiniteLinkedMaskProjection
