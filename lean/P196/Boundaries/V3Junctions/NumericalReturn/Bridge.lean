import P196.Boundaries.V3Junctions.FiniteReturnBridge.Bridge
import P196.Dynamics.Predecessors.DigitSplitting.NumericFibers

/-! Exact numerical endpoint formulation of the existing T72/J24 target.
The original finite-return soundness and fixed-width symmetric injectivity
are reused. No returning junction is supplied.
Compiled and replayed by the official checker in run 51515491455. -/
namespace V3NumericalReturn
open Agent120.Neutral LatticeBand MovingWall P8UniversalPump P8SharpShield
open V3FiniteReturnBridge V3JunctionClosure Agent101

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem val_eq_natValue (w : List Nat) :
    val 10 w = natValue w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      have hc : natValue (a :: w) = a + 10 * natValue w := by
        simp [natValue, DecimalDigits.value_shift, digitFn]
        rfl
      rw [hc, ← ih]
      rfl

/-- List adapter of the established symmetric_value_injective theorem. -/
private theorem raw_eq_of_value_eq
    (a b : List Nat) (ha : ∀ v ∈ a, v ≤ 18)
    (hb : ∀ v ∈ b, v ≤ 18) (hlen : a.length = b.length)
    (hsa : a.reverse = a) (hsb : b.reverse = b)
    (hv : val 10 a = val 10 b) : a = b := by
  have hnv : natValue a = natValue b := by
    rw [← val_eq_natValue a, ← val_eq_natValue b]
    exact hv
  have heqv : DecimalDigits.value (digitFn a) a.length =
      DecimalDigits.value (digitFn b) a.length := by
    simpa only [natValue, ← hlen] using hnv
  have heq := ReverseAddInverse.symmetric_value_injective
    (digitFn a) (digitFn b) a.length
    (bounded_digitFn a 18 ha)
    (by simpa only [hlen] using bounded_digitFn b 18 hb)
    (digitFn_symmetric_of_reverse a hsa)
    (by simpa only [hlen] using digitFn_symmetric_of_reverse b hsb)
    heqv
  apply List.ext_getElem hlen
  intro i hi hj
  simpa only [digitFn_getElem a i hi, digitFn_getElem b i hj] using heq i hi

private theorem repeat_bound (w : List Nat)
    (hw : ∀ v ∈ w, v ≤ 18) (n : Nat) :
    ∀ v ∈ rp w n, v ≤ 18 := by
  induction n with
  | zero => simp
  | succ n ih =>
      intro v hv
      simp only [rp_succ, List.mem_append] at hv
      exact hv.elim (hw v) (ih v)

private theorem append_bound (a b : List Nat)
    (ha : ∀ v ∈ a, v ≤ 18) (hb : ∀ v ∈ b, v ≤ 18) :
    ∀ v ∈ a ++ b, v ≤ 18 := by
  intro v hv
  exact (List.mem_append.mp hv).elim (ha v) (hb v)

private theorem frame_bound (a c : List Nat)
    (ha : ∀ v ∈ a, v ≤ 18) (hc : ∀ v ∈ c, v ≤ 18) :
    ∀ v ∈ frame a c, v ≤ 18 := by
  intro v hv
  simp only [frame, List.mem_append, List.mem_reverse] at hv
  exact hv.elim (fun h => h.elim (ha v) (hc v)) (ha v)

private theorem target_bound (J : List Nat)
    (hJ : ∀ v ∈ J, v ≤ 18) :
    ∀ v ∈ targetWord J, v ≤ 18 := by
  have hV : ∀ v ∈ V 0, v ≤ 18 := by decide
  have hC : ∀ v ∈ C 0, v ≤ 18 := by decide
  have hVr : ∀ v ∈ (V 0).reverse, v ≤ 18 := by
    intro v hv
    exact hV v (List.mem_reverse.mp hv)
  have hinner := append_bound (rp (V 0) 38)
    (C 0 ++ rp (V 0).reverse 38) (repeat_bound (V 0) hV 38)
    (append_bound (C 0) (rp (V 0).reverse 38)
      hC (repeat_bound (V 0).reverse hVr 38))
  have hmid := frame_bound J _ hJ hinner
  have houter := append_bound (cap 0) (rp (tile 0) 8)
    (cap_bounded 0) (repeat_bound (tile 0) (tile_bounded 0) 8)
  have hall := frame_bound (cap 0 ++ rp (tile 0) 8) _ houter hmid
  simpa only [targetWord, template, frame, List.reverse_append, reverse_rp,
    List.append_assoc] using hall

private theorem target_symmetric (J : List Nat) :
    (targetWord J).reverse = targetWord J := by
  rw [target_exact]
  simp [mwtm, reverse_rp, List.append_assoc]

private theorem target_length (J : List Nat) (hJlen : J.length = 24) :
    (targetWord J).length = 676 := by
  rw [target_exact]
  simp [mwtm, length_rp, (phase_bounds (0 : Fin 8)).1,
    (phase_bounds (0 : Fin 8)).2.1, hJlen]

private theorem returned_symmetric (J : List Nat) :
    (wordIter 72 (sourceWord J)).reverse = wordIter 72 (sourceWord J) := by
  change (pairs (digits 10 (val 10 (wordIter 71 (sourceWord J))))).reverse =
    pairs (digits 10 (val 10 (wordIter 71 (sourceWord J))))
  exact pairs_reverse _

/-- In this exact protected family, length676 follows from the existing
orbit theorem. No extra length or symmetry premise is imposed. -/
theorem numeric_return_iff_raw_return
    (J : List Nat) (hJlen : J.length = 24)
    (hJ : ∀ v ∈ J, v ≤ 18) :
    (orbit 10 (val 10 (sourceWord J)) 72 = val 10 (targetWord J)) ↔
      wordIter 72 (sourceWord J) = targetWord J := by
  constructor
  · intro hvalue
    have hlen : (wordIter 72 (sourceWord J)).length = (targetWord J).length := by
      rw [orbit_lengths J hJ hJlen 72 (by decide), target_length J hJlen]
    have hraw : val 10 (wordIter 72 (sourceWord J)) = val 10 (targetWord J) := by
      rw [← orbit_wordIter]
      exact hvalue
    exact raw_eq_of_value_eq _ _
      (wordIter_bounded _ (source_bound J hJ) 72)
      (target_bound J hJ) hlen (returned_symmetric J) (target_symmetric J) hraw
  · intro hraw
    rw [orbit_wordIter, hraw]

/-- Reuse the unchanged original MovingWall cycle assembly. -/
theorem numeric_return_cycle
    (J : List Nat) (hJlen : J.length = 24)
    (hJ : ∀ v ∈ J, v ≤ 18)
    (hvalue : orbit 10 (val 10 (sourceWord J)) 72 = val 10 (targetWord J)) :
    mwcycleOK 10 (edges (junction J) 0 72) (B 0) (U 0)
      (expandedJunction J) (V 0) (C 0) = true :=
  finite_return_cycle J hJlen hJ
    ((numeric_return_iff_raw_return J hJlen hJ).mp hvalue)

/-- Conditional all-time consequence; no returning J is supplied. -/
theorem numeric_return_lychrel
    (J : List Nat) (hJlen : J.length = 24)
    (hJ : ∀ v ∈ J, v ≤ 18)
    (hvalue : orbit 10 (val 10 (sourceWord J)) 72 = val 10 (targetWord J)) :
    0 < val 10 (sourceWord J) ∧ Lychrel 10 (val 10 (sourceWord J)) :=
  finite_return_lychrel J hJlen hJ
    ((numeric_return_iff_raw_return J hJlen hJ).mp hvalue)

#print axioms numeric_return_iff_raw_return
#print axioms numeric_return_cycle
#print axioms numeric_return_lychrel
end V3NumericalReturn
