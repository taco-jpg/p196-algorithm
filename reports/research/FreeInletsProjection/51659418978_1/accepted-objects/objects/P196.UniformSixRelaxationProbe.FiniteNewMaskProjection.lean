import P196.UniformSixRelaxationProbe.SharedPredecessorSixWithGap
import P196.UniformSixRelaxationProbe.EvenEightSixteenFreeInlets

/-! Finite necessary masks for the SAME actual three observed columns.
Indices 0,1,2 mean the absolute columns K,K+1,K+2. Every coefficient
and port is read from one E at the original absolute time.

GapMask keeps the six-row collector on all three columns.
IntervalMask keeps the eight-row coefficient implication, with only
source inlet 6 fixed and the terminal inlet unrestricted.
The two origin margins and finite horizons remain separate.

This adapter supplies no saved-graph membership, Step converse,
all-time fixed-column statement, uniform-right data, or hidden period.
Any inherited graph-coverage premises must be supplied independently. -/
namespace UniformSixRelaxationProbe.FiniteNewMaskProjection
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge N76UniformCapGluing
open SpatialFourRigidity.PeriodFree

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- Row-offset first, observed-column offset second. -/
def coefficients (E : Nat → MWEdge) (t K : Nat) : Nat → Nat → Nat :=
  fun i j => Fields.column E (t+i) (K+j)

def lowPorts (E : Nat → MWEdge) (t K : Nat) : Nat → Nat → Nat :=
  fun i j => Fields.inlet E (t+i) (K+j)

def highPorts (E : Nat → MWEdge) (t K : Nat) : Nat → Nat → Nat :=
  fun i j => Fields.high E (t+i) (K+j)

/-- The exact sixteen-port predicate; all ten hidden witnesses are shared
inside this one six-row collector. -/
def SixPorts (A L H : Nat → Nat → Nat) (j : Nat) : Prop :=
  SharedPredecessorSixWithGap.Supported
    (A 0 j) (A 1 j) (A 2 j) (A 3 j) (A 4 j) (A 5 j)
    (L 0 j) (L 1 j) (L 2 j) (L 3 j) (L 4 j)
    (H 0 j) (H 1 j) (H 2 j) (H 3 j) (H 4 j)

def CoefficientPrefix (A : Nat → Nat → Nat) (j : Nat) : Prop :=
  A 0 j=8 ∧ A 1 j=16 ∧ A 2 j=14 ∧ A 3 j=9 ∧
  A 4 j=0 ∧ A 5 j=0 ∧ A 6 j=0

def GapMask (A L H : Nat → Nat → Nat) : Prop :=
  ∀ j, j<3 → SixPorts A L H j

/-- No restrictions on L 0 through L 5 or on the final target port L 7. -/
def IntervalMask (A L : Nat → Nat → Nat) : Prop :=
  ∀ j, j<3 → CoefficientPrefix A j → L 6 j=0 →
    2≤A 7 j ∧ A 7 j≤6

def BothMasks (A L H : Nat → Nat → Nat) : Prop :=
  GapMask A L H ∧ IntervalMask A L

/-- A rejected six-row tuple, or a completed eight-row forbidden interval
window, in at least one of the three observed columns. -/
def ForbiddenWindow (A L H : Nat → Nat → Nat) : Prop :=
  (∃ j, j<3 ∧ ¬SixPorts A L H j) ∨
  (∃ j, j<3 ∧ CoefficientPrefix A j ∧ L 6 j=0 ∧
    (A 7 j<2 ∨ 6<A 7 j))

private theorem masks_not_forbidden {A L H : Nat → Nat → Nat}
    (hm : BothMasks A L H) : ¬ForbiddenWindow A L H := by
  intro hbad
  rcases hbad with ⟨j,hj,hno⟩ | ⟨j,hj,hpre,hlow,hout⟩
  · exact hno (hm.1 j hj)
  · have hr := hm.2 j hj hpre hlow
    omega

/-- Only source rows t through t+4 need source laws. Row t+5 may be T. -/
theorem fields_gap_mask {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+5≤T) (hK : K+5<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+3≤K) :
    GapMask (coefficients E t K) (lowPorts E t K) (highPorts E t K) := by
  intro j hj
  have hc : K+j+1+2<M := by omega
  have ho' : ∀ u, t≤u → u≤t+5 → origin u+4≤K+j+1 := by
    intro u htu hut
    have hu := ho u htu hut
    omega
  have hs := SharedPredecessorSixWithGap.fields_supported E h t (K+j+1)
    ht hc heven ho'
  have hcol : K+j+1-1=K+j := by omega
  rw [hcol] at hs
  exact hs

/-- Direct reuse of the original First228 collector, at c=K+j+1. -/
theorem first228_gap_mask
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+5 → origin u+3≤K) :
    GapMask (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) (highPorts (edge228 Q) t K) := by
  intro j hj
  have hc : K+j+1+2<(Q 0).length := by omega
  have ho' : ∀ u, t≤u → u≤t+5 → origin u+4≤K+j+1 := by
    intro u htu hut
    have hu := ho u htu hut
    omega
  have hs := SharedPredecessorSixWithGap.first228_supported Q h t (K+j+1)
    hc heven ho'
  have hcol : K+j+1-1=K+j := by omega
  rw [hcol] at hs
  exact hs

/-- Source rows t through t+6 suffice. The eighth coefficient is a target
read, and neither this mask nor its premise reads the final inlet. -/
theorem fields_interval_mask {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+7≤T) (hK : K+5<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    IntervalMask (coefficients E t K) (lowPorts E t K) := by
  intro j hj hpre hlow
  rcases hpre with ⟨hz0,hz1,hz2,hz3,hz4,hz5,hz6⟩
  have hc : K+j+1+2<M := by omega
  have ho' : ∀ u, t≤u → u≤t+7 → origin u+5≤K+j+1 := by
    intro u htu hut
    have hu := ho u htu hut
    omega
  have hs := EvenEightSixteenFreeInlets.coefficient_prefix_next_bounds
    E h t (K+j+1) ht hc heven ho'
  have hcol : K+j+1-1=K+j := by omega
  rw [hcol] at hs
  exact hs hz0 hz1 hz2 hz3 hz4 hz5 hz6 hlow

/-- Direct reuse of the original First228 FreeInlets endpoint. -/
theorem first228_interval_mask
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    IntervalMask (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) := by
  intro j hj hpre hlow
  rcases hpre with ⟨hz0,hz1,hz2,hz3,hz4,hz5,hz6⟩
  have hc : K+j+1+2<(Q 0).length := by omega
  have ho' : ∀ u, t≤u → u≤t+7 → origin u+5≤K+j+1 := by
    intro u htu hut
    have hu := ho u htu hut
    omega
  have hs := EvenEightSixteenFreeInlets.first228_coefficient_prefix_next_bounds
    Q h t (K+j+1) hc heven ho'
  have hcol : K+j+1-1=K+j := by omega
  rw [hcol] at hs
  exact hs hz0 hz1 hz2 hz3 hz4 hz5 hz6 hlow

/-- Both finite masks on the same E and the same three absolute columns.
Their different origin windows are kept as separate named hypotheses. -/
theorem fields_both_masks {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+7≤T) (hK : K+5<M) (heven : t%2=0)
    (hgap : ∀ u, t≤u → u≤t+5 → origin u+3≤K)
    (hinterval : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    BothMasks (coefficients E t K) (lowPorts E t K) (highPorts E t K) := by
  exact ⟨fields_gap_mask E h t K (by omega) hK heven hgap,
    fields_interval_mask E h t K ht hK heven hinterval⟩

theorem first228_both_masks
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (hgap : ∀ u, t≤u → u≤t+5 → origin u+3≤K)
    (hinterval : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    BothMasks (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) (highPorts (edge228 Q) t K) := by
  exact ⟨first228_gap_mask Q h t K hK heven hgap,
    first228_interval_mask Q h t K hK heven hinterval⟩

/-- A forbidden symbolic tuple cannot be the corresponding finite actual
window. This is only the physical-to-mask implication. -/
theorem fields_no_forbidden_window {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t K : Nat)
    (ht : t+7≤T) (hK : K+5<M) (heven : t%2=0)
    (hgap : ∀ u, t≤u → u≤t+5 → origin u+3≤K)
    (hinterval : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    ¬ForbiddenWindow (coefficients E t K) (lowPorts E t K) (highPorts E t K) := by
  exact masks_not_forbidden
    (fields_both_masks E h t K ht hK heven hgap hinterval)

theorem first228_no_forbidden_window
    (Q : Nat → List Nat) (h : First228 Q) (t K : Nat)
    (hK : K+5<(Q 0).length) (heven : t%2=0)
    (hgap : ∀ u, t≤u → u≤t+5 → origin u+3≤K)
    (hinterval : ∀ u, t≤u → u≤t+7 → origin u+4≤K) :
    ¬ForbiddenWindow (coefficients (edge228 Q) t K)
      (lowPorts (edge228 Q) t K) (highPorts (edge228 Q) t K) := by
  exact masks_not_forbidden
    (first228_both_masks Q h t K hK heven hgap hinterval)

#print axioms fields_gap_mask
#print axioms first228_gap_mask
#print axioms fields_interval_mask
#print axioms first228_interval_mask
#print axioms fields_both_masks
#print axioms first228_both_masks
#print axioms fields_no_forbidden_window
#print axioms first228_no_forbidden_window
end UniformSixRelaxationProbe.FiniteNewMaskProjection
