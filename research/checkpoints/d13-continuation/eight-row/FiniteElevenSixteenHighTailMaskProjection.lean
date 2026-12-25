import P196.UniformSixRelaxationProbe.FiniteElevenSixteenMaskProjection
import P196.UniformSixRelaxationProbe.EvenElevenEightSeventeenSixteenHighTailTurn

/-! Necessary eight-row masks on the SAME three finite physical columns.
Only source inlets0..2 are specified. Inlets3..7 are free in the mask.
The actual updates force inlets3,5,6 before the accepted core is applied.
Every earlier mask is retained.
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

/-- Eight coefficients and three specified source inlets; inlets3..7 are free. -/
def ElevenSixteenHighTailPattern (A L : Nat → Nat → Nat) (j : Nat) : Prop :=
  A 0 j=11 ∧ A 1 j=8 ∧ A 2 j=17 ∧ A 3 j=16 ∧
  A 4 j=14 ∧ A 5 j=9 ∧ A 6 j=0 ∧ A 7 j=0 ∧
  L 0 j=0 ∧ L 1 j=1 ∧ L 2 j=0

def ElevenSixteenHighTailMask (A L : Nat → Nat → Nat) : Prop :=
  ∀ j, j<3 → ¬ElevenSixteenHighTailPattern A L j

def ElevenSixteenHighTailNinthMasks (A L H : Nat → Nat → Nat) : Prop :=
  FiniteElevenSixteenMaskProjection.ElevenSixteenNinthMasks A L H ∧
    ElevenSixteenHighTailMask A L

/-- The actual tail updates force the three later source inlets. -/
private theorem tail_inlets {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K j : Nat)
    (ht : t+7≤T) (hK : K+5<M) (hj : j<3) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+3≤K)
    (hw3 : Fields.column E (t+3) (K+j)=16)
    (hw4 : Fields.column E (t+4) (K+j)=14)
    (hw5 : Fields.column E (t+5) (K+j)=9)
    (hw6 : Fields.column E (t+6) (K+j)=0)
    (hw7 : Fields.column E (t+7) (K+j)=0) :
    Fields.inlet E (t+3) (K+j)=1 ∧
    Fields.inlet E (t+5) (K+j)=1 ∧
    Fields.inlet E (t+6) (K+j)=0 := by
  have ho3 := ho (t+3) (by omega) (by omega)
  have ho4 := ho (t+4) (by omega) (by omega)
  have ho5 := ho (t+5) (by omega) (by omega)
  have ho6 := ho (t+6) (by omega) (by omega)
  have ho7 := ho (t+7) (by omega) (by omega)
  have ho4step : origin (t+3+1)+3≤K := by
    simpa only [Nat.add_assoc] using ho4
  have ho6step : origin (t+5+1)+3≤K := by
    simpa only [Nat.add_assoc] using ho6
  have ho7step : origin (t+6+1)+3≤K := by
    simpa only [Nat.add_assoc] using ho7
  have b3 := Physical.inlet_bound E h (t+3) (K+j) (by omega)
  have r3 := Physical.high_bound E h (t+3) (K+j+1) (by omega)
  have s3 := Physical.column_step E h (t+3) (K+j)
    (by omega) (by omega) (by omega) (by omega)
  have g3 : growth (t+3)=0 := by unfold growth; omega
  have e3 : 14=(16+Fields.inlet E (t+3) (K+j))%10+
      (16+Fields.high E (t+3) (K+j+1))%10 := by
    simpa only [g3,Nat.sub_zero,Nat.add_assoc,hw3,hw4] using s3
  have l3 : Fields.inlet E (t+3) (K+j)=1 := by omega
  have b5 := Physical.inlet_bound E h (t+5) (K+j) (by omega)
  have s5 := Physical.column_step E h (t+5) (K+j)
    (by omega) (by omega) (by omega) (by omega)
  have hn6 : Fields.column E (t+5+1) (K+j)=0 := by
    simpa only [Nat.add_assoc] using hw6
  rw [hn6,hw5] at s5
  have l5 : Fields.inlet E (t+5) (K+j)=1 := by omega
  have b6 := Physical.inlet_bound E h (t+6) (K+j) (by omega)
  have s6 := Physical.column_step E h (t+6) (K+j)
    (by omega) (by omega) (by omega) (by omega)
  have hn7 : Fields.column E (t+6+1) (K+j)=0 := by
    simpa only [Nat.add_assoc] using hw7
  rw [hn7,hw6] at s6
  have l6 : Fields.inlet E (t+6) (K+j)=0 := by omega
  exact ⟨l3,l5,l6⟩

/-- The target coefficient at row7 may equal the horizon T. -/
theorem fields_eleven_sixteen_high_tail_mask {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+7≤T) (hK : K+5<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+3≤K) :
    ElevenSixteenHighTailMask (coefficients E t K) (lowPorts E t K) := by
  intro j hj hbad
  rcases hbad with ⟨a0,a1,a2,a3,a4,a5,a6,a7,l0,l1,l2⟩
  obtain ⟨l3,l5,l6⟩ := tail_inlets E h t K j ht hK hj heven ho a3 a4 a5 a6 a7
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
