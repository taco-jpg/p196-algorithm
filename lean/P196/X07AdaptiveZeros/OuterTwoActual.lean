import P196.X07AdaptiveZeros.OuterTwoPotential
import P196.X07AdaptiveZeros.WidthCharge
import P196.Agent104P620Witness.ActualPrefix

/-!
Physical use of the finite outer-two-column potential.  The transition is
identified with the established actual finite-prefix projection, including
its actual inner carry.  No independent normalization mechanism is assumed.
The terminal adapter retains the target's second column, which the earlier
outer-only return data did not expose.
-/
namespace X07AdaptiveZeros

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open SevenColumnProjection

/-- The pure two-column transition is the existing finite-prefix map. -/
theorem outer_two_next_prefix (a b e : Nat) :
    forwardPrefix [a,b] e =
      [(outerTwoNext a b e).1,(outerTwoNext a b e).2] := by
  by_cases hg : (a+(b+e)/10)/10=0
  · simp [forwardPrefix,lowDigits,highDigits,outerTwoNext,outerTwoCarry,hg]
  · simp [forwardPrefix,lowDigits,highDigits,outerTwoNext,outerTwoCarry,hg]

/-- Both retained columns and the overflow are supplied by the actual word.
The only discarded information is beyond the retained prefix. -/
theorem outer_two_actual_transition (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2≤L) :
    outerTwoNext (q 0) (q 1) (carry q (L-2))=
      (nextColumns q L 0,nextColumns q L 1) ∧
    outerTwoCarry (q 0) (q 1) (carry q (L-2))=carry q L := by
  have hp := actual_forwardPrefix q L 2 ha hL
  change forwardPrefix [q 0,q 1] (carry q (L-2))=
    [nextColumns q L 0,nextColumns q L 1] at hp
  rw [outer_two_next_prefix] at hp
  have hfirst := (List.cons.inj hp).1
  have hsecond := (List.cons.inj (List.cons.inj hp).2).1
  have hh := congrArg Prod.fst
    (highDigits_segment q L 0 2 ha.2.2.2.1 (by omega))
  have hcarry : outerTwoCarry (q 0) (q 1) (carry q (L-2))=carry q L := by
    simpa only [segment,highDigits,outerTwoCarry,Nat.zero_add,Nat.sub_zero]
      using hh
  exact ⟨Prod.ext hfirst hsecond,hcarry⟩

/-- The finite potential inequality lifted to one actual decimal step. -/
theorem outer_two_actual_potential_step (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hL : 2≤L) :
    outerTwoPotential (nextColumns q L 0) (nextColumns q L 1)+1≤
      outerTwoPotential (q 0) (q 1)+4*carry q L := by
  have ht := outer_two_actual_transition q L ha hL
  have hp := outer_two_potential_step (q 0) (q 1) (carry q (L-2))
    ha.2.1 (ha.2.2.1 0 (by omega)) (ha.2.2.1 1 (by omega))
    (carry_bounded q L ha.2.2.1 (L-2) (by omega))
  rw [ht.1,ht.2] at hp
  exact hp

theorem regular_target_second (s : Nat) (hs : 2≤s) :
    digitAt (pairs (W 10 s)) 1=0 := by
  have hp := pairs_W 10 (s-2) (by omega)
  rw [show s-2+2=s by omega] at hp
  rw [hp]
  rfl

/-- At an ordinary return, canonical uniqueness identifies the actual
second column with the target-family zero.  Width and the first column
remain available from the established `regular_model_return_data`. -/
theorem regular_model_return_second (r h s : Nat) (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+h)=val 10 (W 10 s)) :
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 1=0 := by
  have hw := (regular_model_return_data r h s hr he).1
  let D := phaseWord 16 r
  change (iterPairs (regularColumns r) D.length h).1=2*s+4 at hw
  have hlen : D.length=2*r+10 := phase16_length r (by omega)
  have hmono := PaperBandBudgets.iter_width (regularColumns r) D.length h
    (regular_admissible r)
  rw [hw] at hmono
  have hs : 2≤s := by omega
  have hcan : DecimalDigits.Canonical (val 10 D) (digitAt D) D.length :=
    (Agent422DecimalCompatibility.canonical_iff _ _ _).mp
      (phase_actual_canonical 16 r (by omega))
  have hrep : ∀ i, i<D.length →
      DecimalDigits.columnSum (digitAt D) D.length i=regularColumns r i := by
    intro i hi
    simpa only [regularColumns,Agent422DecimalCompatibility.columnSum_eq] using
      columnSum_list D i hi
  obtain ⟨d,hc,hfinal⟩ := iterPairs_representation (val 10 D) (digitAt D)
    (regularColumns r) D.length h hcan hrep
  have hnum : Lychrel196.orbit (val 10 D) h=
      Lychrel196.orbit (val 10 (W 10 r)) (16+h) := by
    simp only [PaperX07Predecessors.decimal_orbit_eq]
    rw [orbit_add,sixteen_step_table r 16 hr (by omega)]
  rw [hnum,he] at hc
  have ht : Agent422BaseDigits.Canonical 10 (val 10 (W 10 s))
      (digitAt (W 10 s)) (W 10 s).length := by
    simpa only [phase_zero] using phase_actual_canonical 0 s (by omega)
  have hu := canonical_columns_unique _ d (digitAt (W 10 s))
    (iterPairs (regularColumns r) D.length h).1 (W 10 s).length
    ((Agent422DecimalCompatibility.canonical_iff _ _ _).mpr hc) ht
  have hi : 1<(iterPairs (regularColumns r) D.length h).1 := by omega
  have hit : 1<(W 10 s).length := by rw [W_length]; omega
  have hz := (hu.2 1 hi).trans (columnSum_list (W 10 s) 1 hit)
  rw [regular_target_second s hs] at hz
  have hcolumn : DecimalDigits.columnSum d
      (iterPairs (regularColumns r) D.length h).1 1=0 := by
    simpa only [Agent422DecimalCompatibility.columnSum_eq] using hz
  exact (hfinal 1 hi).symm.trans hcolumn

#print axioms outer_two_next_prefix
#print axioms outer_two_actual_transition
#print axioms outer_two_actual_potential_step
#print axioms regular_target_second
#print axioms regular_model_return_second

end X07AdaptiveZeros
