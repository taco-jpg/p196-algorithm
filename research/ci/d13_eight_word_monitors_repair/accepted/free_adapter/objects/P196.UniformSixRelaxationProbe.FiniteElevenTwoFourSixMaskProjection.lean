import P196.UniformSixRelaxationProbe.EvenElevenTwoFourSixFreeInlets
import P196.UniformSixRelaxationProbe.FiniteLinkedLowTwoMaskProjection

/-! The free-inlet eight-coefficient exclusion on three SAME physical columns.
The standalone mask has no inlet arguments or inlet assumptions.
The combined contract retains the entire previous LinkedLowTwoNinthMasks
predicate, including all prior masks and complete linked support.
This source supplies finite necessity only; it asserts no saved-graph coverage. -/
namespace UniformSixRelaxationProbe.FiniteElevenTwoFourSixMaskProjection
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open UniformSixRelaxationProbe.FiniteNewMaskProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- Exactly eight coefficients; every source and target inlet is free. -/
def ElevenTwoFourSixPattern (A : Nat → Nat → Nat) (j : Nat) : Prop :=
  A 0 j=11 ∧ A 1 j=2 ∧ A 2 j=4 ∧ A 3 j=6 ∧
  A 4 j=14 ∧ A 5 j=9 ∧ A 6 j=0 ∧ A 7 j=0

def ElevenTwoFourSixMask (A : Nat → Nat → Nat) : Prop :=
  ∀ j, j<3 → ¬ElevenTwoFourSixPattern A j

def LinkedFreeInletNinthMasks (A L H : Nat → Nat → Nat) : Prop :=
  FiniteLinkedLowTwoMaskProjection.LinkedLowTwoNinthMasks A L H ∧
    ElevenTwoFourSixMask A

/-- The observed columns are K,K+1,K+2. Row7 is a target and may equal T.
No source inlet, target inlet, hidden witness choice, or period is assumed. -/
theorem fields_eleven_two_four_six_mask {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+7≤T) (hK : K+5<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    ElevenTwoFourSixMask (coefficients E t K) := by
  intro j hj hbad
  rcases hbad with ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩
  have hc : K+j+1+2<M := by omega
  have ho' : ∀ u, t≤u → u≤t+7 → origin u+5≤K+j+1 := by
    intro u htu hut
    have hu := ho u htu hut
    omega
  have hs :=
    EvenElevenTwoFourSixFreeInlets.no_even_eleven_two_four_six_fourteen_nine_zero_zero
      E h t (K+j+1) ht hc heven ho'
  have hcol : K+j+1-1=K+j := by omega
  rw [hcol] at hs
  exact hs a0 a1 a2 a3 a4 a5 a6 a7

theorem first228_eleven_two_four_six_mask
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    ElevenTwoFourSixMask (coefficients (edge228 Q) t K) := by
  exact fields_eleven_two_four_six_mask (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t K
    (Nat.le_refl _) hK heven ho

/-- Preserve the entire previous combined predicate while adding the new
coefficient-only exclusion. The previous nine-row margins are unchanged. -/
theorem fields_linked_free_inlet_ninth_masks {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+8≤T) (hK : K+5<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+6≤K) :
    LinkedFreeInletNinthMasks (coefficients E t K) (lowPorts E t K)
      (highPorts E t K) := by
  have ho7 : ∀ u, t≤u → u≤t+7 → origin u+4≤K := by
    intro u htu hut
    have hu := ho u htu (by omega)
    omega
  exact ⟨FiniteLinkedLowTwoMaskProjection.fields_linked_low_two_ninth_masks
    E h t K ht hK heven ho,
    fields_eleven_two_four_six_mask E h t K (by omega) hK heven ho7⟩

theorem first228_linked_free_inlet_ninth_masks
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+6≤K) :
    LinkedFreeInletNinthMasks (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) (highPorts (edge228 Q) t K) := by
  exact fields_linked_free_inlet_ninth_masks (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+8)) t K
    (Nat.le_refl _) hK heven ho

#print axioms fields_eleven_two_four_six_mask
#print axioms first228_eleven_two_four_six_mask
#print axioms fields_linked_free_inlet_ninth_masks
#print axioms first228_linked_free_inlet_ninth_masks
end UniformSixRelaxationProbe.FiniteElevenTwoFourSixMaskProjection
