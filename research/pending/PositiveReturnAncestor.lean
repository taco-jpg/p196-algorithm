import P196.X07AdaptiveZeros.FifthPredecessorCharge

/-! A reusable physical witness for every ordinary regular-family return.
The witness comes from the exact third-predecessor prefix classification,
not from a numerical charge dichotomy. A nonexceptional third predecessor
has width2*s+2 and is positive; the exceptional prefix[2,12] instead gives
a positive fifth predecessor of that same width. The existing reserve
supplies both time alignments without a new waiting-time hypothesis. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal CarryHistory PaperBandBudgets
open OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

theorem regular_return_positive_ancestor (r m s : Nat)
    (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    ∃ h, (h=m-19 ∨ h=m-21) ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+2 ∧
      ∀ i, i<(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 →
        0<(iterPairs (regularColumns r) (phaseWord 16 r).length h).2 i := by
  have heInt : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1) := by
    simpa only [W_value] using he
  have htime := return_time_bound r m s hr hm hs heInt
  have hclock3 : 16+((m-19)+3)=m := by omega
  have hclock5 : 16+((m-21)+5)=m := by omega
  have hindex : (m-21)+2=m-19 := by omega
  have he3 : Lychrel196.orbit (val 10 (W 10 r)) (16+((m-19)+3))=
      val 10 (W 10 s) := by
    simpa only [hclock3] using he
  have he5 : Lychrel196.orbit (val 10 (W 10 r)) (16+((m-21)+5))=
      val 10 (W 10 s) := by
    simpa only [hclock5] using he
  have hpositive3 := regular_model_third_predecessor_positive_alltime
    r (m-19) s hr he3
  rcases regular_model_return_three_predecessor_prefix r (m-19) s hr he3
      with hexceptional | h14 | h49 | h414
  · have hzero :
        (iterPairs (regularColumns r) (phaseWord 16 r).length ((m-21)+2)).2 0=2 := by
      simpa only [hindex] using hexceptional.1
    have hone :
        (iterPairs (regularColumns r) (phaseWord 16 r).length ((m-21)+2)).2 1=12 := by
      simpa only [hindex] using hexceptional.2.1
    obtain ⟨hw,hpositive⟩ :=
      regular_model_exceptional_fifth_data r (m-21) s hr he5 hzero hone
    exact ⟨m-21,Or.inr rfl,hw,hpositive⟩
  · exact ⟨m-19,Or.inl rfl,h14.2.2,hpositive3⟩
  · exact ⟨m-19,Or.inl rfl,h49.2.2,hpositive3⟩
  · exact ⟨m-19,Or.inl rfl,h414.2.2,hpositive3⟩

/-- The same actual witness is ready for any established total live-gap
potential: its gap is empty and its physical width is exactly2*s+2. -/
theorem regular_return_empty_ancestor (r m s : Nat)
    (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s)) :
    ∃ h, (h=m-19 ∨ h=m-21) ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+2 ∧
      ¬(regularGap r h).1<(regularGap r h).2 := by
  obtain ⟨h,hchoice,hw,hpositive⟩ := regular_return_positive_ancestor r m s hr hm hs he
  exact ⟨h,hchoice,hw,regular_gap_empty_of_model_positive r h hr hpositive⟩

#print axioms regular_return_positive_ancestor
#print axioms regular_return_empty_ancestor
end X07AdaptiveZeros
