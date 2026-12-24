import P196.UniformSixRelaxationProbe.FiniteTripleZeroMaskProjection
import P196.UniformSixRelaxationProbe.EvenEightSixteenTerminalSix
import P196.UniformSixRelaxationProbe.EvenEightSixteenTerminalEight

/-! Necessary ninth-row masks for the SAME actual three observed columns.
The eight-row coefficient prefix is read from one E at absolute columns
K,K+1,K+2. Terminal6 with source inlet6=0 forces inlet7=1 and row8 in13..14;
terminal8 with source inlet6=1 forces inlet7=1 and row8 in17..18.
Row8 may be the final target. Its inlet is unrestricted.

The combined predicate retains the entire earlier BinaryZeroMasks.
No saved-graph membership, physical converse, hidden period, all-time
fixed-column statement or P196 verdict is supplied by this adapter.
Source-only until its own strict/replay/imported-audit gate succeeds. -/
namespace UniformSixRelaxationProbe.FiniteNinthMaskProjection
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree
open UniformSixRelaxationProbe.FiniteNewMaskProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- Row-offset first, observed-column offset second; the eighth value is explicit. -/
def EightPrefix (A : Nat → Nat → Nat) (j terminal : Nat) : Prop :=
  A 0 j=8 ∧ A 1 j=16 ∧ A 2 j=14 ∧ A 3 j=9 ∧
  A 4 j=0 ∧ A 5 j=0 ∧ A 6 j=0 ∧ A 7 j=terminal

/-- Only inlet6 is a premise and inlet7 is concluded. No inlet8 occurs. -/
def NinthMask (A L : Nat → Nat → Nat) : Prop :=
  ∀ j, j<3 →
    (EightPrefix A j 6 → L 6 j=0 →
      L 7 j=1 ∧ 13≤A 8 j ∧ A 8 j≤14) ∧
    (EightPrefix A j 8 → L 6 j=1 →
      L 7 j=1 ∧ 17≤A 8 j ∧ A 8 j≤18)

def BinaryZeroNinthMasks (A L H : Nat → Nat → Nat) : Prop :=
  FiniteTripleZeroMaskProjection.BinaryZeroMasks A L H ∧ NinthMask A L

/-- The common margin supplies both extra TerminalEight depth premises.
Source row7 is strictly before T, while target row8 may equal T. -/
theorem fields_ninth_mask {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+8≤T) (hK : K+5<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+6≤K) :
    NinthMask (coefficients E t K) (lowPorts E t K) := by
  intro j hj
  have hc : K+j+1+2<M := by omega
  have hcol : K+j+1-1=K+j := by omega
  have hsource7 : t+7<T := by omega
  have ho8 : ∀ u, t≤u → u≤t+8 → origin u+5≤K+j+1 := by
    intro u hu hU
    have hou := ho u hu hU
    omega
  have ho7 : ∀ u, t≤u → u≤t+7 → origin u+5≤K+j+1 := by
    intro u hu hU
    exact ho8 u hu (by omega)
  have hdeep0 : origin (t+1)+7≤K+j+1 := by
    have hou := ho (t+1) (by omega) (by omega)
    omega
  have hdeep2 : origin (t+3)+6≤K+j+1 := by
    have hou := ho (t+3) (by omega) (by omega)
    omega
  constructor
  · intro hp hl6
    rcases hp with ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩
    have hn := EvenEightSixteenTerminalSix.coefficient_prefix_six_forces_next_inlet
      E h t (K+j+1) hsource7 hc heven ho7
    have hb := EvenEightSixteenTerminalSix.coefficient_prefix_six_next_bounds
      E h t (K+j+1) ht hc heven ho8
    rw [hcol] at hn hb
    exact ⟨hn a0 a1 a2 a3 a4 a5 a6 a7 hl6,
      hb a0 a1 a2 a3 a4 a5 a6 a7 hl6⟩
  · intro hp hl6
    rcases hp with ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩
    have hn := EvenEightSixteenTerminalEight.coefficient_prefix_eight_forces_next_inlet
      E h t (K+j+1) hsource7 hc heven ho7 hdeep0 hdeep2
    have hb := EvenEightSixteenTerminalEight.coefficient_prefix_eight_next_bounds
      E h t (K+j+1) ht hc heven ho8 hdeep0 hdeep2
    rw [hcol] at hn hb
    exact ⟨hn a0 a1 a2 a3 a4 a5 a6 a7 hl6,
      hb a0 a1 a2 a3 a4 a5 a6 a7 hl6⟩

/-- Genuine First228 supplies one finite field contract through target row8. -/
theorem first228_ninth_mask
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+6≤K) :
    NinthMask (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) := by
  exact fields_ninth_mask (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+8)) t K
    (Nat.le_refl _) hK heven ho

/-- Every earlier binary, zero-pattern and SAME-witness gap clause is retained. -/
theorem fields_binary_zero_ninth_masks {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+8≤T) (hK : K+5<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+6≤K) :
    BinaryZeroNinthMasks (coefficients E t K) (lowPorts E t K)
      (highPorts E t K) := by
  have ho7 : ∀ u, t≤u → u≤t+7 → origin u+4≤K := by
    intro u hu hU
    have hou := ho u hu (by omega)
    omega
  exact ⟨FiniteTripleZeroMaskProjection.fields_binary_zero_masks
    E h t K (by omega) hK heven ho7,
    fields_ninth_mask E h t K ht hK heven ho⟩

theorem first228_binary_zero_ninth_masks
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+8 → origin u+6≤K) :
    BinaryZeroNinthMasks (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) (highPorts (edge228 Q) t K) := by
  exact fields_binary_zero_ninth_masks (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+8)) t K
    (Nat.le_refl _) hK heven ho

#print axioms fields_ninth_mask
#print axioms first228_ninth_mask
#print axioms fields_binary_zero_ninth_masks
#print axioms first228_binary_zero_ninth_masks
end UniformSixRelaxationProbe.FiniteNinthMaskProjection
