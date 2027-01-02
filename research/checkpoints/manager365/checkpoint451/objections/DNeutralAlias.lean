import Init

/- Source-only objection witness for source0edc.
The FlatCell declaration below is literal from the selected source.
Two consecutive D cells have matching ordinary/reflected ports.
No full actual196 history, canonical row, symmetry or terminal completion
is claimed. No compiler/native execution has occurred. -/
namespace Review.ActualFourteenSixteenC14OlderSixthAlias

private structure FlatCell
    (a lo hi loNext hiNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  emitted : out = (a+lo)%10+(a+hiNext)%10

theorem consecutive_d_cells :
    FlatCell 17 0 1 1 0 14 ∧ FlatCell 8 1 0 0 1 18 := by
  constructor
  · exact ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
  · exact ⟨by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩

theorem ordinary_one_reflected_zero_does_not_bound_output :
    ¬ (∀ a loNext hiNext out : Nat,
      FlatCell a 1 0 loNext hiNext out → out ≤ 17) := by
  intro claimed
  have eighteen := claimed 8 0 1 18 consecutive_d_cells.2
  exact (show ¬ (18 : Nat) ≤ 17 from by decide) eighteen

end Review.ActualFourteenSixteenC14OlderSixthAlias
