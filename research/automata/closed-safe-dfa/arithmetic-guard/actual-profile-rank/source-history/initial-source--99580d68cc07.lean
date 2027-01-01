import P196.CarrySwitchOriginalStockMass

/-! Every cofinal actual full profile of an admissible original row has
positive infinite-coordinate rank. The proof uses the public actual stock
mass decomposition and the original all-time width lower bound.
No low-switch bound, greatest-rank condition, return or recurrence is assumed.
SOURCE_ONLY_NOT_COMPILED. -/
namespace N152CarrySeparation.CarrySwitchOriginalActualProfilePositiveRank

open PaperThreeRun
open N152CarrySeparation.CarrySwitchProfileFragments
open N152CarrySeparation.CarrySwitchStockLineage
open N152CarrySeparation.CarrySwitchOriginalProfileSuccessor (markedPattern)
open N152CarrySeparation.CarrySwitchOriginalRuns (actualRuns)
open N152CarrySeparation.CarrySwitchPhysicalEvolution (fullWidth halfWidth)
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily (Candidate ActualProfile)
open N152CarrySeparation.CarrySwitchOriginalCommonWindow (Realizes)
open N152CarrySeparation.CarrySwitchOriginalStockMass
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/- This structural helper unfolds only the existing rank, mark and
stockLengths definitions. It requires no realization-to-Fits adapter. -/
private theorem rank_zero_stock_lengths (ps : List MarkedRun) (rs : List Run)
    (hz : N152CarrySeparation.CarrySwitchProfileFragments.rank ps = 0) :
    stockLengths ps rs = [] := by
  induction ps generalizing rs with
  | nil => cases rs <;> rfl
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      cases o with
      | none =>
          simp only [N152CarrySeparation.CarrySwitchProfileFragments.rank,
            mark,if_pos rfl] at hz
          omega
      | some v =>
          have hTail : N152CarrySeparation.CarrySwitchProfileFragments.rank ps = 0 := by
            simpa only [N152CarrySeparation.CarrySwitchProfileFragments.rank,
              mark,Option.some_ne_none,if_false,Nat.zero_add] using hz
          cases rs with
          | nil => rfl
          | cons r rs => exact ih rs hTail

/-- A cofinal original full profile always has at least one infinite slot.
Only admissibility and the unchanged actual-profile predicate are required. -/
theorem actual_profile_rank_pos (q : Nat → Nat) (L threshold : Nat)
    (ha : FoldedDecimal.Admissible L q) (c : Candidate)
    (hc : ActualProfile q L threshold c) :
    0 < N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank c := by
  by_cases hz : N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank c = 0
  · have hRank := N152CarrySeparation.CarrySwitchProfileFragments.rank_ofFn
      c.1.1.length (fun i : Fin c.1.1.length => (c.1.1[i],c.2 i))
    change N152CarrySeparation.CarrySwitchProfileFragments.rank
        (markedPattern c.1.1 c.2) =
      N152CarrySeparation.CarrySwitchOriginalPeriodicFamily.rank c at hRank
    have hMarked : N152CarrySeparation.CarrySwitchProfileFragments.rank
        (markedPattern c.1.1 c.2) = 0 := hRank.trans hz
    let finiteTotal := fixedFiniteTotal (markedPattern c.1.1 c.2)
    obtain ⟨n,hn,hControl,hCoordinates⟩ := hc (8*finiteTotal+9)
    have hReal : Realizes q L threshold c (8*finiteTotal+9) n :=
      ⟨hControl,hCoordinates⟩
    have hEmpty := rank_zero_stock_lengths
      (markedPattern c.1.1 c.2) (actualRuns q L n) hMarked
    have hMass := actual_stock_length_decomposition
      q L threshold c (8*finiteTotal+9) n hReal
    simp only [hEmpty,List.sum_nil,Nat.zero_add] at hMass
    have hHalf : fullWidth q L n / 2 = finiteTotal := hMass.symm
    have hWidth := DecimalWidthGrowth.width_lower_bound q L n ha
    change n+4*L ≤ 4*fullWidth q L n+4 at hWidth
    omega
  · omega

#print axioms actual_profile_rank_pos

end N152CarrySeparation.CarrySwitchOriginalActualProfilePositiveRank
