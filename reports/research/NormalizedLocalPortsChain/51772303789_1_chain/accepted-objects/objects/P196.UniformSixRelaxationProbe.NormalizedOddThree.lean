import P196.UniformSixRelaxationProbe.OddExtremalTurn
import P196.UniformSixRelaxationProbe.FiniteNormalizedFieldReadouts

/-! The exact original odd-three predicate is preserved by a fixed clock
normalization. The already accepted physical rise and fall theorems exchange
under coefficient complement. Only the first two source coefficients need
bounds; the third coefficient may be at the final horizon T.
No accepted physical theorem is rederived. -/
namespace UniformSixRelaxationProbe.NormalizedOddThree

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
open StationaryTripleCycle FiniteNormalizedFieldReadouts

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Complement exchanges the two original extremal implications.
There is deliberately no bound on the final value c. -/
theorem turns_normalized (rotation a b c : Nat)
    (ha : a<=18) (hb : b<=18) (h : Turns a b c) :
    Turns (normalizeCoefficient rotation a)
      (normalizeCoefficient rotation b) (normalizeCoefficient rotation c) := by
  by_cases hr : rotation%2=0
  · simpa only [normalizeCoefficient,if_pos hr] using h
  · simp only [normalizeCoefficient,if_neg hr]
    unfold Turns at h ⊢
    constructor
    · intro hlo hhi he
      have ha4 : 4<=a := by omega
      have ha8 : a<=8 := by omega
      have hbmax : b=2*a+2 := by omega
      have hfall := h.2 ha4 ha8 hbmax
      omega
    · intro hlo hhi he
      have ha10 : 10<=a := by omega
      have ha14 : a<=14 := by omega
      have hbmin : b=2*(a-10) := by omega
      have hrise := h.1 ha10 ha14 hbmin
      omega

/-- Every actual odd three-row window satisfies precisely the original
Turns predicate after any fixed normalization rotation. Absolute time parity,
the physical column, and the original origin margin are unchanged. -/
theorem fields_normalized_odd_three {M T : Nat}
    (E : Nat -> MWEdge) (h : Fields.Laws E M T) (rotation t c : Nat)
    (ht : t+2<=T) (hc : c+2<M) (hodd : t%2=1)
    (ho : forall u, t<=u -> u<=t+2 -> origin u+3<=c) :
    Turns (normalizeCoefficient rotation (Fields.column E t (c-1)))
      (normalizeCoefficient rotation (Fields.column E (t+1) (c-1)))
      (normalizeCoefficient rotation (Fields.column E (t+2) (c-1))) := by
  have ht0 : t<T := by omega
  have ht1 : t+1<T := by omega
  have raw : Turns (Fields.column E t (c-1))
      (Fields.column E (t+1) (c-1)) (Fields.column E (t+2) (c-1)) := by
    unfold Turns
    constructor
    · intro hlo hhi he
      exact OddExtremalTurn.odd_minimal_high_forces_rise
        E h t c (Fields.column E t (c-1))
        ht hc hodd ho hlo hhi rfl he
    · intro hlo hhi he
      exact OddExtremalTurn.odd_maximal_low_forces_fall
        E h t c (Fields.column E t (c-1))
        ht hc hodd ho hlo hhi rfl he
  exact turns_normalized rotation
    (Fields.column E t (c-1)) (Fields.column E (t+1) (c-1))
    (Fields.column E (t+2) (c-1))
    (Physical.column_bound E h t (c-1) ht0)
    (Physical.column_bound E h (t+1) (c-1) ht1) raw

/-- Genuine original First228 form with the third row at its exact
finite horizon. No saved-core membership, return, or hidden period is assumed. -/
theorem first228_normalized_odd_three
    (Q : Nat -> List Nat) (h : First228 Q) (rotation t c : Nat)
    (hc : c+2<(Q 0).length) (hodd : t%2=1)
    (ho : forall u, t<=u -> u<=t+2 -> origin u+3<=c) :
    Turns (normalizeCoefficient rotation (SpatialFourRigidity.column Q t (c-1)))
      (normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+1) (c-1)))
      (normalizeCoefficient rotation (SpatialFourRigidity.column Q (t+2) (c-1))) := by
  exact fields_normalized_odd_three (edge228 Q)
    (First228Fields.first228_column_laws Q h (t+2)) rotation t c
    (Nat.le_refl _) hc hodd ho

#print axioms turns_normalized
#print axioms fields_normalized_odd_three
#print axioms first228_normalized_odd_three
end UniformSixRelaxationProbe.NormalizedOddThree
