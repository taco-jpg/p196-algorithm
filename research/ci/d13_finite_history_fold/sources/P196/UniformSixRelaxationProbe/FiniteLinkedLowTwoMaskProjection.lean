import P196.UniformSixRelaxationProbe.LinkedEightRowLowTwo
import P196.UniformSixRelaxationProbe.FiniteElevenSixteenHighTailMaskProjection
import P196.UniformSixRelaxationProbe.FiniteLinkedMaskProjection

/-! The stronger one-inlet obstruction on the same three actual columns.
The combined contract keeps every earlier mask and complete linked support.
All finite time, width, and moving-origin premises remain explicit. -/
namespace UniformSixRelaxationProbe.FiniteLinkedLowTwoMaskProjection
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open UniformSixRelaxationProbe.FiniteNewMaskProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def LowTwoPattern (A L : Nat → Nat → Nat) (j : Nat) : Prop :=
  A 0 j=11 ∧ A 1 j=8 ∧ A 2 j=17 ∧ A 3 j=16 ∧
  A 4 j=14 ∧ A 5 j=9 ∧ A 6 j=0 ∧ A 7 j=0 ∧ L 2 j=0

def LowTwoMask (A L : Nat → Nat → Nat) : Prop :=
  ∀ j, j<3 → ¬LowTwoPattern A L j

def LinkedLowTwoNinthMasks (A L H : Nat → Nat → Nat) : Prop :=
  FiniteElevenSixteenHighTailMaskProjection.ElevenSixteenHighTailNinthMasks A L H ∧
    FiniteLinkedMaskProjection.LinkedSixMask A L H ∧ LowTwoMask A L

/-- Only low2 is fixed. The observed columns are K,K+1,K+2, and the
target coefficient at row7 may coincide with the finite horizon. -/
theorem fields_low_two_mask {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+7≤T) (hK : K+5<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    LowTwoMask (coefficients E t K) (lowPorts E t K) := by
  intro j hj hbad
  rcases hbad with ⟨a0,a1,a2,a3,a4,a5,a6,a7,l2⟩
  have hc : K+j+1+2<M := by omega
  have ho' : ∀ u, t≤u → u≤t+7 → origin u+5≤K+j+1 := by
    intro u htu hut
    have hu := ho u htu hut
    omega
  have hs := LinkedEightRowLowTwo.no_eight_row_low_two
    E h t (K+j+1) ht hc heven ho'
  have hcol : K+j+1-1=K+j := by omega
  rw [hcol] at hs
  exact hs ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ l2

theorem first228_low_two_mask
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    LowTwoMask (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) := by
  exact fields_low_two_mask (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t K
    (Nat.le_refl _) hK heven ho

/-- A single finite physical contract retains the old nine-row masks,
the full two-body linked support, and the stronger one-inlet exclusion. -/
theorem fields_linked_low_two_ninth_masks {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+8≤T) (hK : K+5<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+6≤K) :
    LinkedLowTwoNinthMasks (coefficients E t K) (lowPorts E t K)
      (highPorts E t K) := by
  have ho7 : ∀ u, t≤u → u≤t+7 → origin u+4≤K := by
    intro u htu hut
    have hu := ho u htu (by omega)
    omega
  have ho5 : ∀ u, t≤u → u≤t+5 → origin u+4≤K := by
    intro u htu hut
    exact ho7 u htu (by omega)
  exact ⟨FiniteElevenSixteenHighTailMaskProjection.fields_eleven_sixteen_high_tail_ninth_masks
    E h t K ht hK heven ho,
    FiniteLinkedMaskProjection.fields_linked_mask E h t K (by omega) hK heven ho5,
    fields_low_two_mask E h t K (by omega) hK heven ho7⟩

theorem first228_linked_low_two_ninth_masks
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+6≤K) :
    LinkedLowTwoNinthMasks (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) (highPorts (edge228 Q) t K) := by
  exact fields_linked_low_two_ninth_masks (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+8)) t K
    (Nat.le_refl _) hK heven ho

#print axioms fields_low_two_mask
#print axioms first228_low_two_mask
#print axioms fields_linked_low_two_ninth_masks
#print axioms first228_linked_low_two_ninth_masks
end UniformSixRelaxationProbe.FiniteLinkedLowTwoMaskProjection
