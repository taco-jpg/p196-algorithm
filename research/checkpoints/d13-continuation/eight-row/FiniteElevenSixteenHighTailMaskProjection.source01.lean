import P196.UniformSixRelaxationProbe.FiniteElevenSixteenMaskProjection
import P196.UniformSixRelaxationProbe.EvenElevenEightSeventeenSixteenHighTailTurn

/-! Necessary eight-row masks on the SAME three finite physical columns.
Source inlet4 and terminal inlet7 are free. Every earlier mask is retained.
These finite-horizon implications do not assert graph coverage, a physical
converse, periodic hidden ports, or a P196 verdict. -/
namespace UniformSixRelaxationProbe.FiniteElevenSixteenHighTailMaskProjection
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open UniformSixRelaxationProbe.FiniteNewMaskProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- Eight coefficients, six specified source inlets; inlets4 and7 are free. -/
def ElevenSixteenHighTailPattern (A L : Nat → Nat → Nat) (j : Nat) : Prop :=
  A 0 j=11 ∧ A 1 j=8 ∧ A 2 j=17 ∧ A 3 j=16 ∧
  A 4 j=14 ∧ A 5 j=9 ∧ A 6 j=0 ∧ A 7 j=0 ∧
  L 0 j=0 ∧ L 1 j=1 ∧ L 2 j=0 ∧ L 3 j=1 ∧ L 5 j=1 ∧ L 6 j=0

def ElevenSixteenHighTailMask (A L : Nat → Nat → Nat) : Prop :=
  ∀ j, j<3 → ¬ElevenSixteenHighTailPattern A L j

def ElevenSixteenHighTailNinthMasks (A L H : Nat → Nat → Nat) : Prop :=
  FiniteElevenSixteenMaskProjection.ElevenSixteenNinthMasks A L H ∧
    ElevenSixteenHighTailMask A L

/-- The target coefficient at row7 may equal the horizon T. -/
theorem fields_eleven_sixteen_high_tail_mask {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+7≤T) (hK : K+5<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+3≤K) :
    ElevenSixteenHighTailMask (coefficients E t K) (lowPorts E t K) := by
  intro j hj hbad
  rcases hbad with ⟨a0,a1,a2,a3,a4,a5,a6,a7,l0,l1,l2,l3,l5,l6⟩
  have hc : K+j+1+2<M := by omega
  have ho' : ∀ u, t≤u → u≤t+7 → origin u+4≤K+j+1 := by
    intro u htu hut
    have hu := ho u htu hut
    omega
  have hs :=
    EvenElevenEightSeventeenSixteenHighTailTurn.no_even_eleven_eight_seventeen_sixteen_fourteen_nine_zero_zero_free_fourth_inlet
      E h t (K+j+1) ht hc heven ho'
  have hcol : K+j+1-1=K+j := by omega
  rw [hcol] at hs
  exact hs a0 a1 a2 a3 a4 a5 a6 a7 l0 l1 l2 l3 l5 l6

theorem first228_eleven_sixteen_high_tail_mask
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+3≤K) :
    ElevenSixteenHighTailMask (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) := by
  exact fields_eleven_sixteen_high_tail_mask (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t K
    (Nat.le_refl _) hK heven ho

/-- The old nine-row margin supplies both old masks and the eight-row word. -/
theorem fields_eleven_sixteen_high_tail_ninth_masks {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+8≤T) (hK : K+5<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+6≤K) :
    ElevenSixteenHighTailNinthMasks (coefficients E t K) (lowPorts E t K)
      (highPorts E t K) := by
  have ho7 : ∀ u, t≤u → u≤t+7 → origin u+3≤K := by
    intro u htu hut
    have hu := ho u htu (by omega)
    omega
  exact ⟨FiniteElevenSixteenMaskProjection.fields_eleven_sixteen_ninth_masks
    E h t K ht hK heven ho,
    fields_eleven_sixteen_high_tail_mask E h t K (by omega) hK heven ho7⟩

theorem first228_eleven_sixteen_high_tail_ninth_masks
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+6≤K) :
    ElevenSixteenHighTailNinthMasks (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) (highPorts (edge228 Q) t K) := by
  exact fields_eleven_sixteen_high_tail_ninth_masks (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+8)) t K
    (Nat.le_refl _) hK heven ho

#print axioms fields_eleven_sixteen_high_tail_mask
#print axioms first228_eleven_sixteen_high_tail_mask
#print axioms fields_eleven_sixteen_high_tail_ninth_masks
#print axioms first228_eleven_sixteen_high_tail_ninth_masks
end UniformSixRelaxationProbe.FiniteElevenSixteenHighTailMaskProjection
