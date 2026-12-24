import P196.X07AdaptiveZeros.ThirdPredecessorRoute
import P196.X07AdaptiveZeros.ThirdPredecessorImageDepthFinite

/-!
After five actual additions, a state which lands at a regular N_s (s>=5)
in three further additions has only positive paired columns, provided the
initial width is at least five. Every prefix link uses the real carries
and width of the same complete trajectory. No carry realization is assumed.
-/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal CarryHistory PaperBandBudgets
open OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open SevenColumnProjection ThirdImageDepth

/-- Actual prefixes along one trajectory satisfy the existing inverse
relation. Width monotonicity supplies every required source-width guard. -/
theorem actual_prefix_history_predecessor
    (q : Nat → Nat) (L k t : Nat) (ha : Admissible L q)
    (hk0 : 0<k) (hk : k≤L) :
    wordPrefix (iterPairs q L t).2 k ∈
      SevenColumn.prefixPredecessors (wordPrefix (iterPairs q L (t+1)).2 k) := by
  have hat := CarryHistory.iterPairs_admissible q L t ha
  have hwidth := iter_width q L t ha
  exact actual_mem_prefixPredecessors (iterPairs q L t).2
    (iterPairs q L t).1 k hat hk0 (by omega)

/-- An eighteen-outer state followed by five leading paired nines cannot
have five earlier actual states whose widths are at least five. -/
theorem no_late_eighteen_nine_prefix
    (q : Nat → Nat) (L t : Nat) (ha : Admissible L q)
    (hL : 5≤L) (ht : 5≤t)
    (ho : (iterPairs q L t).2 0=18)
    (hn : wordPrefix (nextColumns (iterPairs q L t).2 (iterPairs q L t).1) 5=
      [9,9,9,9,9]) : False := by
  let p := fun i => wordPrefix (iterPairs q L i).2 5
  have hpre := fun i => actual_prefix_history_predecessor q L 5 i ha (by decide) hL
  have h5 : p t ∈ SevenColumn.prefixPredecessors [9,9,9,9,9] := by
    have h := hpre t
    change p t ∈ SevenColumn.prefixPredecessors
      (wordPrefix (nextColumns (iterPairs q L t).2 (iterPairs q L t).1) 5) at h
    rwa [hn] at h
  have houter : (p t).headD 0=18 := by
    change (iterPairs q L t).2 0=18
    exact ho
  have h4 : p (t-1)∈SevenColumn.prefixPredecessors (p t) := by
    simpa only [show t-1+1=t by omega] using hpre (t-1)
  have h3 : p (t-2)∈SevenColumn.prefixPredecessors (p (t-1)) := by
    simpa only [show t-2+1=t-1 by omega] using hpre (t-2)
  have h2 : p (t-3)∈SevenColumn.prefixPredecessors (p (t-2)) := by
    simpa only [show t-3+1=t-2 by omega] using hpre (t-3)
  have h1 : p (t-4)∈SevenColumn.prefixPredecessors (p (t-3)) := by
    simpa only [show t-4+1=t-3 by omega] using hpre (t-4)
  have h0 : p (t-5)∈SevenColumn.prefixPredecessors (p (t-4)) := by
    simpa only [show t-5+1=t-4 by omega] using hpre (t-5)
  exact no_five_prefix_preimages (p (t-5)) (p (t-4)) (p (t-3))
    (p (t-2)) (p (t-1)) (p t) h5 houter h4 h3 h2 h1 h0

/-- A five-step actual history restores third-predecessor positivity.
The canonical model at time t may be any ordinary realization of that
paired state; all three terminal additions are ordinary. -/
theorem regular_three_predecessor_positive_after_five
    (q : Nat → Nat) (L t n s : Nat) (d : Nat → Nat)
    (ha : Admissible L q) (hL : 5≤L) (ht : 5≤t)
    (hc : DecimalDigits.Canonical n d (iterPairs q L t).1)
    (hrep : ∀ i, i<(iterPairs q L t).1 →
      columnSum d (iterPairs q L t).1 i=(iterPairs q L t).2 i)
    (hs : 5≤s)
    (he : Lychrel196.step (Lychrel196.step (Lychrel196.step n))=
      val 10 (W 10 s)) :
    ∀ i, i<(iterPairs q L t).1 → 0<(iterPairs q L t).2 i := by
  intro i hi
  by_cases hp : 0<(iterPairs q L t).2 i
  · exact hp
  · have hz : (iterPairs q L t).2 i=0 := by omega
    let Q := (iterPairs q L t).2
    let M := (iterPairs q L t).1
    have hzero := regular_three_predecessor_zero_forces_overflow
      n M s d Q hc hrep (by omega) he ⟨i,hi,hz⟩
    obtain ⟨e,hcNext,hrepNext⟩ := representation_next n d Q M hc hrep
    obtain ⟨hwidth,hshape⟩ := regular_two_predecessor_model_shape_overflow
      (Lychrel196.step n) (nextWidth Q M) s e (nextColumns Q M)
      hcNext hrepNext (by omega) hzero.2.1 he
    have hnine : ∀ j, j<5 → nextColumns Q M j=9 := by
      intro j hj
      rw [hshape j (by omega),if_neg (by omega)]
    have hn : wordPrefix (nextColumns Q M) 5=[9,9,9,9,9] := by
      change [nextColumns Q M 0,nextColumns Q M 1,nextColumns Q M 2,
        nextColumns Q M 3,nextColumns Q M 4]=[9,9,9,9,9]
      rw [hnine 0 (by decide),hnine 1 (by decide),hnine 2 (by decide),
        hnine 3 (by decide),hnine 4 (by decide)]
    exact False.elim (no_late_eighteen_nine_prefix q L t ha hL ht
      hzero.2.2.2.2.1 hn)

/-- The ordinary large-regular application supplies every width premise.
For a return at time 16+h, h>=8, the actual paired state three additions
before that return is positive. The target bound s>=5 follows from the
existing canonical return-width theorem and monotone width. -/
theorem regular_model_third_predecessor_positive
    (r h s : Nat) (hr : 20≤r) (hh : 8≤h)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+h)=val 10 (W 10 s)) :
    ∀ i, i<(iterPairs (regularColumns r) (phaseWord 16 r).length (h-3)).1 →
      0<(iterPairs (regularColumns r) (phaseWord 16 r).length (h-3)).2 i := by
  let D := phaseWord 16 r
  have hlen : D.length=2*r+10 := phase16_length r (by omega)
  have hwidth := (regular_model_return_data r h s hr he).1
  have hmono := iter_width (regularColumns r) D.length h (regular_admissible r)
  have hs : 5≤s := by
    change (iterPairs (regularColumns r) D.length h).1=2*s+4 at hwidth
    omega
  have hcan : DecimalDigits.Canonical (val 10 D) (digitAt D) D.length :=
    (Agent422DecimalCompatibility.canonical_iff _ _ _).mp
      (phase_actual_canonical 16 r (by omega))
  have hrep : ∀ i, i<D.length →
      columnSum (digitAt D) D.length i=regularColumns r i := by
    intro i hi
    simpa only [regularColumns,Agent422DecimalCompatibility.columnSum_eq] using
      columnSum_list D i hi
  obtain ⟨d,hc,hfinal⟩ := iterPairs_representation (val 10 D) (digitAt D)
    (regularColumns r) D.length (h-3) hcan hrep
  have hnum : Lychrel196.orbit (val 10 D) h=
      Lychrel196.orbit (val 10 (W 10 r)) (16+h) := by
    simp only [PaperX07Predecessors.decimal_orbit_eq]
    rw [orbit_add,sixteen_step_table r 16 hr (by omega)]
  have hthree :
      Lychrel196.step (Lychrel196.step (Lychrel196.step
        (Lychrel196.orbit (val 10 D) (h-3))))=val 10 (W 10 s) := by
    change Lychrel196.orbit (val 10 D) (h-3+3)=val 10 (W 10 s)
    rw [show h-3+3=h by omega,hnum]
    exact he
  exact regular_three_predecessor_positive_after_five (regularColumns r)
    D.length (h-3) (Lychrel196.orbit (val 10 D) (h-3)) s d
    (regular_admissible r) (by omega) (by omega) hc hfinal hs hthree

#print axioms actual_prefix_history_predecessor
#print axioms no_late_eighteen_nine_prefix
#print axioms regular_three_predecessor_positive_after_five
#print axioms regular_model_third_predecessor_positive
end X07AdaptiveZeros

