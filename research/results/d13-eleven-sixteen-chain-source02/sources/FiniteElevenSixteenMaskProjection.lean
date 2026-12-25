import P196.UniformSixRelaxationProbe.FiniteElevenNinthMaskProjection
import P196.UniformSixRelaxationProbe.EvenElevenEightSeventeenSixteenTurn

/-! Necessary masks on the SAME three finite physical columns.
The new six-row word uses source inlets0..4; target inlet5 is free.
Every earlier physical mask remains in the combined contract.
No graph coverage, hidden period, physical converse or P196 verdict follows.
This source awaits strict compilation, SAME-object replay and imported audit. -/
namespace UniformSixRelaxationProbe.FiniteElevenSixteenMaskProjection
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open UniformSixRelaxationProbe.FiniteNewMaskProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- Five actual source inlets; the sixth coefficient is a target only. -/
def ElevenSixteenPattern (A L : Nat → Nat → Nat) (j : Nat) : Prop :=
  A 0 j=11 ∧ A 1 j=8 ∧ A 2 j=17 ∧ A 3 j=16 ∧
  A 4 j=14 ∧ A 5 j=9 ∧
  L 0 j=0 ∧ L 1 j=1 ∧ L 2 j=0 ∧ L 3 j=1 ∧ L 4 j=0

def ElevenSixteenMask (A L : Nat → Nat → Nat) : Prop :=
  ∀ j, j<3 → ¬ElevenSixteenPattern A L j

def ElevenSixteenNinthMasks (A L H : Nat → Nat → Nat) : Prop :=
  FiniteElevenNinthMaskProjection.ElevenNinthMasks A L H ∧
    ElevenSixteenMask A L

/-- Only source rows0..4 are used; target row5 may equal T. -/
theorem fields_eleven_sixteen_mask {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+5≤T) (hK : K+5<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+3≤K) :
    ElevenSixteenMask (coefficients E t K) (lowPorts E t K) := by
  intro j hj hbad
  rcases hbad with ⟨a0,a1,a2,a3,a4,a5,l0,l1,l2,l3,l4⟩
  have hc : K+j+1+2<M := by omega
  have ho' : ∀ u, t≤u → u≤t+5 → origin u+4≤K+j+1 := by
    intro u htu hut
    have hu := ho u htu hut
    omega
  have hs := EvenElevenEightSeventeenSixteenTurn.no_even_eleven_eight_seventeen_sixteen_fourteen_nine
    E h t (K+j+1) ht hc heven ho'
  have hcol : K+j+1-1=K+j := by omega
  rw [hcol] at hs
  exact hs a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4

theorem first228_eleven_sixteen_mask
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+3≤K) :
    ElevenSixteenMask (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) := by
  exact fields_eleven_sixteen_mask (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+5)) t K
    (Nat.le_refl _) hK heven ho

/-- The existing nine-row margin supplies both old masks and the new word. -/
theorem fields_eleven_sixteen_ninth_masks {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+8≤T) (hK : K+5<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+6≤K) :
    ElevenSixteenNinthMasks (coefficients E t K) (lowPorts E t K)
      (highPorts E t K) := by
  have ho5 : ∀ u, t≤u → u≤t+5 → origin u+3≤K := by
    intro u htu hut
    have hu := ho u htu (by omega)
    omega
  exact ⟨FiniteElevenNinthMaskProjection.fields_eleven_ninth_masks
    E h t K ht hK heven ho,
    fields_eleven_sixteen_mask E h t K (by omega) hK heven ho5⟩

theorem first228_eleven_sixteen_ninth_masks
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+6≤K) :
    ElevenSixteenNinthMasks (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) (highPorts (edge228 Q) t K) := by
  exact fields_eleven_sixteen_ninth_masks (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+8)) t K
    (Nat.le_refl _) hK heven ho

#print axioms fields_eleven_sixteen_mask
#print axioms first228_eleven_sixteen_mask
#print axioms fields_eleven_sixteen_ninth_masks
#print axioms first228_eleven_sixteen_ninth_masks
end UniformSixRelaxationProbe.FiniteElevenSixteenMaskProjection
