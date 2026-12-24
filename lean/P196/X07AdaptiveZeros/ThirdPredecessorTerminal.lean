import P196.X07AdaptiveZeros.ThirdPredecessorSeedExclusion
import P196.X07AdaptiveZeros.TwoPredecessorCharge

/-! Exact third-predecessor alternatives for an ordinary regular-family
return. The all-growth eighteen branch is excluded by the finite backward
component and the phase-sixteen seed. Existing prefix inverses, complete
two-predecessor shapes, canonical trajectory representation and width laws
are reused. No new potential table or numerical return bound is asserted. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal CarryHistory PaperBandBudgets
open OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open SevenColumnProjection

theorem prefix_predecessors_five_four :
    SevenColumn.prefixPredecessors [5,4]=[[2,12],[14,9]] := by decide

theorem prefix_predecessors_nine_nine :
    SevenColumn.prefixPredecessors [9,9]=[[4,9],[4,14],[18,0],[18,9]] := by decide

theorem prefix_predecessors_two_twelve :
    SevenColumn.prefixPredecessors [2,12]=[[1,6]] := by decide

private theorem actual_pair_carry (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2≤L) :
    carry q L=(q 0+(q 1+carry q (L-2))/10)/10 :=
  (outer_two_actual_transition q L ha hL).2.symm

private theorem actual_inverse_five_four (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2≤L)
    (h0 : nextColumns q L 0=5) (h1 : nextColumns q L 1=4) :
    (q 0=2 ∧ q 1=12 ∧ carry q L=0) ∨
      (q 0=14 ∧ q 1=9 ∧ carry q L=1) := by
  have hp := actual_mem_prefixPredecessors q L 2 ha (by decide) hL
  change [q 0,q 1]∈SevenColumn.prefixPredecessors
    [nextColumns q L 0,nextColumns q L 1] at hp
  rw [h0,h1,prefix_predecessors_five_four] at hp
  have hc : (q 0=2 ∧ q 1=12) ∨ (q 0=14 ∧ q 1=9) := by simpa using hp
  have hg := actual_pair_carry q L ha hL
  have he := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  rcases hc with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · refine Or.inl ⟨h0,h1,?_⟩
    rw [h0,h1] at hg
    omega
  · refine Or.inr ⟨h0,h1,?_⟩
    rw [h0,h1] at hg
    omega

private theorem actual_inverse_nine_nine (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2≤L)
    (h0 : nextColumns q L 0=9) (h1 : nextColumns q L 1=9) :
    (q 0=4 ∧ q 1=9 ∧ carry q L=0) ∨
      (q 0=4 ∧ q 1=14 ∧ carry q L=0) ∨ q 0=18 := by
  have hp := actual_mem_prefixPredecessors q L 2 ha (by decide) hL
  change [q 0,q 1]∈SevenColumn.prefixPredecessors
    [nextColumns q L 0,nextColumns q L 1] at hp
  rw [h0,h1,prefix_predecessors_nine_nine] at hp
  have hc : (q 0=4 ∧ q 1=9) ∨ (q 0=4 ∧ q 1=14) ∨
      (q 0=18 ∧ q 1=0) ∨ (q 0=18 ∧ q 1=9) := by simpa using hp
  have hg := actual_pair_carry q L ha hL
  have he := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  rcases hc with ⟨h0,h1⟩ | ⟨h0,h1⟩ | ⟨h0,h1⟩ | ⟨h0,h1⟩
  · refine Or.inl ⟨h0,h1,?_⟩
    rw [h0,h1] at hg
    omega
  · refine Or.inr (Or.inl ⟨h0,h1,?_⟩)
    rw [h0,h1] at hg
    omega
  · exact Or.inr (Or.inr h0)
  · exact Or.inr (Or.inr h0)

private theorem regular_model_canonical_columns (r h : Nat) (hr : 20≤r) :
    ∃ d, DecimalDigits.Canonical
      (Lychrel196.orbit (val 10 (W 10 r)) (16+h)) d
        (iterPairs (regularColumns r) (phaseWord 16 r).length h).1 ∧
      ∀ i, i<(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 →
        columnSum d (iterPairs (regularColumns r) (phaseWord 16 r).length h).1 i=
          (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 i := by
  let D := phaseWord 16 r
  have hc : DecimalDigits.Canonical (val 10 D) (digitAt D) D.length :=
    (Agent422DecimalCompatibility.canonical_iff _ _ _).mp
      (phase_actual_canonical 16 r (by omega))
  have hp : ∀ i, i<D.length → columnSum (digitAt D) D.length i=regularColumns r i := by
    intro i hi
    simpa only [regularColumns,Agent422DecimalCompatibility.columnSum_eq] using
      columnSum_list D i hi
  obtain ⟨d,hd,hrep⟩ := iterPairs_representation (val 10 D) (digitAt D)
    (regularColumns r) D.length h hc hp
  have hn : Lychrel196.orbit (val 10 D) h=
      Lychrel196.orbit (val 10 (W 10 r)) (16+h) := by
    simp only [PaperX07Predecessors.decimal_orbit_eq]
    rw [orbit_add,sixteen_step_table r 16 hr (by omega)]
  rw [hn] at hd
  exact ⟨d,hd,hrep⟩

private theorem regular_model_return_target_large (r h s : Nat) (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+h)=val 10 (W 10 s)) : 5≤s := by
  have hw := (regular_model_return_data r h s hr he).1
  have hm := iter_width (regularColumns r) (phaseWord 16 r).length h
    (regular_admissible r)
  have hlen := phase16_length r (by omega)
  omega

private theorem regular_two_predecessor_five_nines (r h s : Nat)
    (hr : 20≤r) (hs : 5≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+2))=val 10 (W 10 s))
    (hw : (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+2) :
    wordPrefix (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 5=
      [9,9,9,9,9] := by
  obtain ⟨d,hc,hrep⟩ := regular_model_canonical_columns r h hr
  have he' : Lychrel196.orbit (val 10 (W 10 r)) (16+((h+1)+1))=
      val 10 (W 10 s) := by simpa only [Nat.add_assoc] using he
  have hwNext := (regular_model_return_predecessor_prefix r (h+1) s hr he').2.2
  have ha := CarryHistory.iterPairs_admissible (regularColumns r)
    (phaseWord 16 r).length h (regular_admissible r)
  have hwidth := PaperLowCenters.width_add_carry
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).1 ha
  change (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).1=
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).1+
      carry (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        (iterPairs (regularColumns r) (phaseWord 16 r).length h).1 at hwidth
  have hg : carry (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=1 := by omega
  have htwo : Lychrel196.step (Lychrel196.step
      (Lychrel196.orbit (val 10 (W 10 r)) (16+h)))=val 10 (W 10 s) := by
    change Lychrel196.orbit (val 10 (W 10 r)) ((16+h)+2)=val 10 (W 10 s)
    simpa only [Nat.add_assoc] using he
  obtain ⟨_,hshape⟩ := regular_two_predecessor_model_shape_overflow _ _ s d
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
    hc hrep (by omega) hg htwo
  have hn : ∀ i, i<5 →
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 i=9 := by
    intro i hi
    rw [hshape i (by omega),if_neg (by omega)]
  change [_,_,_,_,_]=[9,9,9,9,9]
  rw [hn 0 (by decide),hn 1 (by decide),hn 2 (by decide),
    hn 3 (by decide),hn 4 (by decide)]

/-- All alternatives are actual prefixes and actual widths. The terminal
all-growth branch is absent for every phase-sixteen starting time. -/
theorem regular_model_return_three_predecessor_prefix (r h s : Nat) (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+3))=val 10 (W 10 s)) :
    ((iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0=2 ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 1=12 ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+3) ∨
    ((iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0=14 ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 1=9 ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+2) ∨
    ((iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0=4 ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 1=9 ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+2) ∨
    ((iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0=4 ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 1=14 ∧
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+2) := by
  have hs := regular_model_return_target_large r (h+3) s hr he
  have he' : Lychrel196.orbit (val 10 (W 10 r)) (16+((h+1)+2))=
      val 10 (W 10 s) := by simpa only [Nat.add_assoc] using he
  have hp := regular_model_return_two_predecessor_prefix r (h+1) s hr he'
  have ha := CarryHistory.iterPairs_admissible (regularColumns r)
    (phaseWord 16 r).length h (regular_admissible r)
  have hmono := iter_width (regularColumns r) (phaseWord 16 r).length h
    (regular_admissible r)
  have hlen := phase16_length r (by omega)
  have hL : 2≤(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 := by omega
  have hw := PaperLowCenters.width_add_carry
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).1 ha
  change (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).1=
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).1+
      carry (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        (iterPairs (regularColumns r) (phaseWord 16 r).length h).1 at hw
  rcases hp with ⟨hp0,hp1,hpw⟩ | ⟨hp0,hp1,hpw⟩
  · have hc := actual_inverse_five_four
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).1 ha hL hp0 hp1
    rcases hc with ⟨h0,h1,hg⟩ | ⟨h0,h1,hg⟩
    · exact Or.inl ⟨h0,h1,by omega⟩
    · exact Or.inr (Or.inl ⟨h0,h1,by omega⟩)
  · have hc := actual_inverse_nine_nine
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).1 ha hL hp0 hp1
    rcases hc with ⟨h0,h1,hg⟩ | ⟨h0,h1,hg⟩ | h0
    · exact Or.inr (Or.inr (Or.inl ⟨h0,h1,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h0,h1,by omega⟩))
    · have hn := regular_two_predecessor_five_nines r (h+1) s hr hs he' hpw
      exact False.elim (ThirdSeedExclusion.no_eighteen_nine_prefix_of_head_eight
        (regularColumns r) (phaseWord 16 r).length h (regular_admissible r)
        (by omega) (regular_front_values r hr).1 h0 hn)

/-- Positivity now has no waiting-time hypothesis for a large regular seed. -/
theorem regular_model_third_predecessor_positive_alltime (r h s : Nat)
    (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+3))=val 10 (W 10 s)) :
    ∀ i, i<(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 →
      0<(iterPairs (regularColumns r) (phaseWord 16 r).length h).2 i := by
  have hs := regular_model_return_target_large r (h+3) s hr he
  have hp := regular_model_return_three_predecessor_prefix r h s hr he
  have hnot : (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0≠18 := by
    rcases hp with h|h|h|h <;> omega
  obtain ⟨d,hc,hrep⟩ := regular_model_canonical_columns r h hr
  have hthree : Lychrel196.step (Lychrel196.step (Lychrel196.step
      (Lychrel196.orbit (val 10 (W 10 r)) (16+h))))=val 10 (W 10 s) := by
    change Lychrel196.orbit (val 10 (W 10 r)) ((16+h)+3)=val 10 (W 10 s)
    simpa only [Nat.add_assoc] using he
  intro i hi
  by_cases hpositive : 0<(iterPairs (regularColumns r) (phaseWord 16 r).length h).2 i
  · exact hpositive
  · have hz := regular_three_predecessor_zero_forces_overflow _ _ s d
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
      hc hrep (by omega) hthree ⟨i,hi,by omega⟩
    exact False.elim (hnot hz.2.2.2.2.1)

theorem regular_three_predecessor_gap_empty (r h s : Nat) (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+3))=val 10 (W 10 s)) :
    ¬(regularGap r h).1<(regularGap r h).2 := by
  have hp := regular_model_third_predecessor_positive_alltime r h s hr he
  have hlen := phase16_length r (by omega)
  have hwidth := iter_width (regularColumns r) (phaseWord 16 r).length h
    (regular_admissible r)
  have hhi := gapBounds_upper (regularColumns r) (phaseWord 16 r).length 8 r h
  change (regularGap r h).2≤r at hhi
  have hz := zero_gap_trajectory (regularColumns r) (phaseWord 16 r).length 8 r h
    (regular_admissible r) (by omega)
    (fun i hi hj => phase16_zero_columns r i hr hi hj)
  change Band (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
    (regularGap r h).1 (regularGap r h).2 0 at hz
  intro hgap
  have hzero := hz (regularGap r h).1 (Nat.le_refl _) hgap
  have hpositive := hp (regularGap r h).1 (by omega)
  omega

/-- The remaining wide third-predecessor branch has a unique preceding
outer pair and no width growth at that preceding step. -/
theorem actual_exceptional_previous_prefix (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2≤L)
    (h0 : nextColumns q L 0=2) (h1 : nextColumns q L 1=12) :
    q 0=1 ∧ q 1=6 ∧ carry q L=0 ∧ nextWidth q L=L := by
  have hp := actual_mem_prefixPredecessors q L 2 ha (by decide) hL
  change [q 0,q 1]∈SevenColumn.prefixPredecessors
    [nextColumns q L 0,nextColumns q L 1] at hp
  rw [h0,h1,prefix_predecessors_two_twelve] at hp
  have hc : q 0=1 ∧ q 1=6 := by simpa using hp
  have hg := actual_pair_carry q L ha hL
  have he := carry_bounded q L ha.2.2.1 (L-2) (by omega)
  rw [hc.1,hc.2] at hg
  have hg0 : carry q L=0 := by omega
  have hw := PaperLowCenters.width_add_carry q L ha
  exact ⟨hc.1,hc.2,hg0,by omega⟩

theorem regular_model_exceptional_previous_prefix (r h : Nat) (hr : 20≤r)
    (h0 : (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).2 0=2)
    (h1 : (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).2 1=12) :
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 0=1 ∧
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 1=6 ∧
    carry (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=0 ∧
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=
      (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).1 := by
  have ha := CarryHistory.iterPairs_admissible (regularColumns r)
    (phaseWord 16 r).length h (regular_admissible r)
  have hm := iter_width (regularColumns r) (phaseWord 16 r).length h
    (regular_admissible r)
  have hlen := phase16_length r (by omega)
  obtain ⟨ha0,ha1,hg,hw⟩ := actual_exceptional_previous_prefix
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).1 ha (by omega) h0 h1
  exact ⟨ha0,ha1,hg,hw.symm⟩

#print axioms prefix_predecessors_five_four
#print axioms prefix_predecessors_nine_nine
#print axioms prefix_predecessors_two_twelve
#print axioms regular_model_return_three_predecessor_prefix
#print axioms regular_model_third_predecessor_positive_alltime
#print axioms regular_three_predecessor_gap_empty
#print axioms actual_exceptional_previous_prefix
#print axioms regular_model_exceptional_previous_prefix
end X07AdaptiveZeros

