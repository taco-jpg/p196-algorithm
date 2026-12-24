import P196.X07AdaptiveZeros.InitialCarry
import P196.X07AdaptiveZeros.OuterThreeReachable

/-!
The existing literal X07 phase-sixteen word has first three paired columns
[8,10,10] for r >= 20. The first two values are reused; the third is the
displayed low digit 9 plus the reflected high digit 1. This identifies the
physical starting prefix for the existing relaxed reachability obstruction.
No ordinary realization of the later binary-carry path is asserted.
-/

namespace X07AdaptiveZeros.PhaseThreePrefix

open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open SevenColumnProjection
open X07AdaptiveZeros.OuterThreeCycle X07AdaptiveZeros.OuterThreeReachable

theorem regular_third_column (r : Nat) (hr : 20 ≤ r) :
    regularColumns r 2 = 10 := by
  have hlen := phase16_length r (by omega)
  have hhigh : digitAt (phaseWord 16 r) (2*r+7) = 1 := by
    simp only [phaseWord,sourceRow,Row.word,band]
    rw [digitAt_append_right [7,2,9,6,6,5,2] _ (2*r+7) (by
      simp only [List.length_cons,List.length_nil,List.length_replicate]
      omega)]
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
    rw [digitAt_append_right (List.replicate (r-7) 0) _ (2*r+7-7) (by
      simp only [List.length_cons,List.length_nil,List.length_replicate]
      omega)]
    simp only [List.length_replicate]
    rw [digitAt_append_right [5,8,5,5,5,4,5,8,5] _ (2*r+7-7-(r-7)) (by
      simp only [List.length_cons,List.length_nil,List.length_replicate]
      omega)]
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
    rw [digitAt_append_right (List.replicate (r-7) 0) _
        (2*r+7-7-(r-7)-9) (by
      simp only [List.length_cons,List.length_nil,List.length_replicate]
      omega)]
    simp only [List.length_replicate]
    rw [show 2*r+7-7-(r-7)-9-(r-7)=5 by omega]
    rfl
  unfold regularColumns
  rw [←columnSum_list (phaseWord 16 r) 2 (by omega)]
  change digitAt (phaseWord 16 r) 2 +
    digitAt (phaseWord 16 r) ((phaseWord 16 r).length-1-2) = 10
  rw [hlen,show 2*r+10-1-2=2*r+7 by omega,hhigh]
  rfl

/-- These are the three actual paired columns of the complete phase word. -/
theorem regular_three_prefix (r : Nat) (hr : 20 ≤ r) :
    wordPrefix (regularColumns r) 3 = phase16Prefix := by
  have h0 := (regular_front_values r hr).1
  have h1 := regular_second_column r hr
  have h2 := regular_third_column r hr
  change [regularColumns r 0, regularColumns r 1, regularColumns r 2] = [8,10,10]
  rw [h0,h1,h2]

/-- Reachability is in the established binary-carry prefix relaxation.
Only its initial word is identified with the actual phase-sixteen prefix. -/
theorem regular_three_prefix_reaches_cycle (r : Nat) (hr : 20 ≤ r) :
    Sprint.Agent03.Reach (wordPrefix (regularColumns r) 3) p0 := by
  rw [regular_three_prefix r hr]
  exact phase16_reaches_cycle

theorem regular_three_prefix_rate_lower_bound (r : Nat) (hr : 20 ≤ r)
    (weight allowance : Int) (H : List Nat → Int)
    (hbound : ∀ s e,
      Sprint.Agent03.Reach (wordPrefix (regularColumns r) 3) s →
      PrefixOK s → e ≤ 1 →
      H (forwardPrefix s e) + weight ≤
        H s + allowance * ((highDigits s e).1 : Int)) :
    4 * weight ≤ allowance := by
  rw [regular_three_prefix r hr] at hbound
  exact reachable_three_prefix_potential_rate_lower_bound weight allowance H hbound

#print axioms regular_third_column
#print axioms regular_three_prefix
#print axioms regular_three_prefix_reaches_cycle
#print axioms regular_three_prefix_rate_lower_bound

end X07AdaptiveZeros.PhaseThreePrefix
