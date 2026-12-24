import P196.UniformSixRelaxationProbe.FiniteNewMaskProjection
import P196.UniformSixRelaxationProbe.EvenEightSixteenLastInlet

/-! A conservative binary-last strengthening of the finite three-column masks.
All coefficient and port projections are reused from FiniteNewMaskProjection.
The interval reads the actual SOURCE inlet at offset6; the target inlet at
offset7 is unrestricted. Both finite origin windows remain explicit.

This module adds only direct API applications and propositional composition.
It supplies no saved159 membership, full Step bridge, realization converse,
persistent fixed column, uniform-right premise, or hidden-period condition. -/
namespace UniformSixRelaxationProbe.FiniteBinaryMaskProjection
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open UniformSixRelaxationProbe.FiniteNewMaskProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- No inlet equality is assumed. L6 is the actual last source inlet,
and no occurrence of the target inlet L7 is needed. -/
def BinaryIntervalMask (A L : Nat → Nat → Nat) : Prop :=
  ∀ j, j<3 → CoefficientPrefix A j →
    2+4*L 6 j≤A 7 j ∧ A 7 j≤6+2*L 6 j

def BinaryBothMasks (A L H : Nat → Nat → Nat) : Prop :=
  GapMask A L H ∧ BinaryIntervalMask A L

def BinaryForbiddenWindow (A L H : Nat → Nat → Nat) : Prop :=
  (∃ j, j<3 ∧ ¬SixPorts A L H j) ∨
  (∃ j, j<3 ∧ CoefficientPrefix A j ∧
    (A 7 j<2+4*L 6 j ∨ 6+2*L 6 j<A 7 j))

/-- The previously defined zero-last-inlet mask is retained. -/
theorem binary_interval_implies_zero_interval {A L : Nat → Nat → Nat}
    (hm : BinaryIntervalMask A L) : IntervalMask A L := by
  intro j hj hpre hzero
  have hs := hm j hj hpre
  simpa only [hzero,Nat.mul_zero,Nat.add_zero] using hs

theorem binary_both_implies_old_both {A L H : Nat → Nat → Nat}
    (hm : BinaryBothMasks A L H) : BothMasks A L H := by
  exact ⟨hm.1,binary_interval_implies_zero_interval hm.2⟩

private theorem binary_masks_not_forbidden {A L H : Nat → Nat → Nat}
    (hm : BinaryBothMasks A L H) : ¬BinaryForbiddenWindow A L H := by
  intro hbad
  rcases hbad with ⟨j,hj,hno⟩ | ⟨j,hj,hpre,hout⟩
  · exact hno (hm.1 j hj)
  · have hs := hm.2 j hj hpre
    omega

/-- The SAME actual columns, with source offsets0..6 and target offset7.
The final target may equal T; the target inlet is never a premise. -/
theorem fields_binary_interval_mask {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+7≤T) (hK : K+5<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    BinaryIntervalMask (coefficients E t K) (lowPorts E t K) := by
  intro j hj hpre
  rcases hpre with ⟨hz0,hz1,hz2,hz3,hz4,hz5,hz6⟩
  have hc : K+j+1+2<M := by omega
  have ho' : ∀ u, t≤u → u≤t+7 → origin u+5≤K+j+1 := by
    intro u htu hut
    have hu := ho u htu hut
    omega
  have hs := EvenEightSixteenLastInlet.coefficient_prefix_binary_last_bounds
    E h t (K+j+1) ht hc heven ho'
  have hcol : K+j+1-1=K+j := by omega
  rw [hcol] at hs
  exact hs hz0 hz1 hz2 hz3 hz4 hz5 hz6

theorem first228_binary_interval_mask
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    BinaryIntervalMask (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) := by
  intro j hj hpre
  rcases hpre with ⟨hz0,hz1,hz2,hz3,hz4,hz5,hz6⟩
  have hc : K+j+1+2<(Q 0).length := by omega
  have ho' : ∀ u, t≤u → u≤t+7 → origin u+5≤K+j+1 := by
    intro u htu hut
    have hu := ho u htu hut
    omega
  have hs := EvenEightSixteenLastInlet.first228_coefficient_prefix_binary_last_bounds
    Q h t (K+j+1) hc heven ho'
  have hcol : K+j+1-1=K+j := by omega
  rw [hcol] at hs
  exact hs hz0 hz1 hz2 hz3 hz4 hz5 hz6

theorem fields_binary_both_masks {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+7≤T) (hK : K+5<M) (heven : t%2=0)
    (hgap : ∀ u, t≤u → u≤t+5 → origin u+3≤K)
    (hinterval : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    BinaryBothMasks (coefficients E t K) (lowPorts E t K) (highPorts E t K) := by
  exact ⟨fields_gap_mask E h t K (by omega) hK heven hgap,
    fields_binary_interval_mask E h t K ht hK heven hinterval⟩

theorem first228_binary_both_masks
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (hgap : ∀ u, t≤u → u≤t+5 → origin u+3≤K)
    (hinterval : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    BinaryBothMasks (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) (highPorts (edge228 Q) t K) := by
  exact ⟨first228_gap_mask Q h t K hK heven hgap,
    first228_binary_interval_mask Q h t K hK heven hinterval⟩

theorem fields_no_binary_forbidden_window {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+7≤T) (hK : K+5<M) (heven : t%2=0)
    (hgap : ∀ u, t≤u → u≤t+5 → origin u+3≤K)
    (hinterval : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    ¬BinaryForbiddenWindow (coefficients E t K) (lowPorts E t K) (highPorts E t K) := by
  exact binary_masks_not_forbidden
    (fields_binary_both_masks E h t K ht hK heven hgap hinterval)

theorem first228_no_binary_forbidden_window
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (hgap : ∀ u, t≤u → u≤t+5 → origin u+3≤K)
    (hinterval : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    ¬BinaryForbiddenWindow (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) (highPorts (edge228 Q) t K) := by
  exact binary_masks_not_forbidden
    (first228_binary_both_masks Q h t K hK heven hgap hinterval)

#print axioms binary_interval_implies_zero_interval
#print axioms binary_both_implies_old_both
#print axioms fields_binary_interval_mask
#print axioms first228_binary_interval_mask
#print axioms fields_binary_both_masks
#print axioms first228_binary_both_masks
#print axioms fields_no_binary_forbidden_window
#print axioms first228_no_binary_forbidden_window
end UniformSixRelaxationProbe.FiniteBinaryMaskProjection
