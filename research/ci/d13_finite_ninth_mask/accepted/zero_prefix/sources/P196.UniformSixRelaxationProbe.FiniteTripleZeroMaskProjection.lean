import P196.UniformSixRelaxationProbe.FiniteBinaryMaskProjection
import P196.UniformSixRelaxationProbe.EvenTripleZeroSevenTurn

/-! Necessary finite masks for the same three actual observed columns.
The eight-row pattern retains exactly four source-inlet bits.
All earlier binary-interval and SAME-witness gap conditions remain.
No graph coverage, physical converse, hidden period or P196 verdict follows.
Pending strict compilation, same-object replay and imported audits. -/
namespace UniformSixRelaxationProbe.FiniteTripleZeroMaskProjection
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open UniformSixRelaxationProbe.FiniteNewMaskProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- Only source offsets2,3,5,6 occur; the target inlet is absent. -/
def TripleZeroPattern (A L : Nat → Nat → Nat) (j : Nat) : Prop :=
  A 0 j=0 ∧ A 1 j=0 ∧ A 2 j=0 ∧ A 3 j=7 ∧
  A 4 j=15 ∧ A 5 j=5 ∧ A 6 j=11 ∧ A 7 j=6 ∧
  L 2 j=0 ∧ L 3 j=1 ∧ L 5 j=1 ∧ L 6 j=0

def TripleZeroMask (A L : Nat → Nat → Nat) : Prop :=
  ∀ j, j<3 → ¬TripleZeroPattern A L j

def BinaryZeroMasks (A L H : Nat → Nat → Nat) : Prop :=
  FiniteBinaryMaskProjection.BinaryBothMasks A L H ∧ TripleZeroMask A L

/-- Source rows0..6 are used; target row7 may equalT. -/
theorem fields_triple_zero_mask {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+7≤T) (hK : K+5<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    TripleZeroMask (coefficients E t K) (lowPorts E t K) := by
  intro j hj hbad
  rcases hbad with ⟨a0,a1,a2,a3,a4,a5,a6,a7,l2,l3,l5,l6⟩
  have hc : K+j+1+2<M := by omega
  have ho' : ∀ u, t≤u → u≤t+7 → origin u+5≤K+j+1 := by
    intro u htu hut
    have hu := ho u htu hut
    omega
  have hs := EvenTripleZeroSevenTurn.no_even_zero_zero_zero_seven_fifteen_five_eleven_six
    E h t (K+j+1) ht hc heven ho'
  have hcol : K+j+1-1=K+j := by omega
  rw [hcol] at hs
  exact hs a0 a1 a2 a3 a4 a5 a6 a7 l2 l3 l5 l6

theorem first228_triple_zero_mask
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    TripleZeroMask (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) := by
  exact fields_triple_zero_mask (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t K
    (Nat.le_refl _) hK heven ho

/-- The shorter gap margin follows from the common eight-row margin. -/
theorem fields_binary_zero_masks {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+7≤T) (hK : K+5<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    BinaryZeroMasks (coefficients E t K) (lowPorts E t K)
      (highPorts E t K) := by
  have hgap : ∀ u, t≤u → u≤t+5 → origin u+3≤K := by
    intro u htu hut
    have hu := ho u htu (by omega)
    omega
  exact ⟨FiniteBinaryMaskProjection.fields_binary_both_masks
    E h t K ht hK heven hgap ho,
    fields_triple_zero_mask E h t K ht hK heven ho⟩

theorem first228_binary_zero_masks
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    BinaryZeroMasks (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) (highPorts (edge228 Q) t K) := by
  exact fields_binary_zero_masks (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+7)) t K
    (Nat.le_refl _) hK heven ho

#print axioms fields_triple_zero_mask
#print axioms first228_triple_zero_mask
#print axioms fields_binary_zero_masks
#print axioms first228_binary_zero_masks
end UniformSixRelaxationProbe.FiniteTripleZeroMaskProjection
