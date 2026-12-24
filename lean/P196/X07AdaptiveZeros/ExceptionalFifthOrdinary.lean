import P196.X07AdaptiveZeros.ExceptionalFifthActual
import P196.X07AdaptiveZeros.ThirdPredecessorTerminal
import P196.X07AdaptiveZeros.TwoPredecessorLanguage

/-! Ordinary-orbit application of the accepted complete exceptional Route.
The same iterPairs trajectory supplies every width, prefix, carry and
successor equation. The nongrowth two-predecessor language supplies its
actual Route and centre. No independent exterior or closing carry is used. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open PaperBandBudgets Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open RegularInverseLanguage
set_option Elab.async false

private theorem exceptional_regular_representation (r t : Nat) (hr : 20≤r) :
    ∃ d, DecimalDigits.Canonical
      (Lychrel196.orbit (val 10 (W 10 r)) (16+t)) d
        (iterPairs (regularColumns r) (phaseWord 16 r).length t).1 ∧
      ∀ i, i<(iterPairs (regularColumns r) (phaseWord 16 r).length t).1 →
        columnSum d (iterPairs (regularColumns r) (phaseWord 16 r).length t).1 i=
          (iterPairs (regularColumns r) (phaseWord 16 r).length t).2 i := by
  let D := phaseWord 16 r
  have hc : DecimalDigits.Canonical (val 10 D) (digitAt D) D.length :=
    (Agent422DecimalCompatibility.canonical_iff _ _ _).mp
      (phase_actual_canonical 16 r (by omega))
  have hp : ∀ i, i<D.length →
      columnSum (digitAt D) D.length i=regularColumns r i := by
    intro i hi
    simpa only [regularColumns,Agent422DecimalCompatibility.columnSum_eq] using
      columnSum_list D i hi
  obtain ⟨d,hd,hrep⟩ := iterPairs_representation (val 10 D) (digitAt D)
    (regularColumns r) D.length t hc hp
  have hn : Lychrel196.orbit (val 10 D) t=
      Lychrel196.orbit (val 10 (W 10 r)) (16+t) := by
    simp only [PaperX07Predecessors.decimal_orbit_eq]
    rw [orbit_add,sixteen_step_table r 16 hr (by omega)]
  rw [hn] at hd
  exact ⟨d,hd,hrep⟩

/-- An ordinary regular return whose third predecessor has prefix[2,12]
has a positive fifth predecessor of width2*s+2. All times are measured
from the existing phase-sixteen row, and no waiting-time premise is added. -/
theorem regular_model_exceptional_fifth_data (r h s : Nat) (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+5))=val 10 (W 10 s))
    (hzero : (iterPairs (regularColumns r) (phaseWord 16 r).length (h+2)).2 0=2)
    (hone : (iterPairs (regularColumns r) (phaseWord 16 r).length (h+2)).2 1=12) :
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+2 ∧
      ∀ i, i<(iterPairs (regularColumns r) (phaseWord 16 r).length h).1 →
        0<(iterPairs (regularColumns r) (phaseWord 16 r).length h).2 i := by
  let z := iterPairs (regularColumns r) (phaseWord 16 r).length
  change (z h).1=2*s+2 ∧ ∀ i, i<(z h).1 → 0<(z h).2 i
  have ha (t : Nat) : Admissible (z t).1 (z t).2 :=
    CarryHistory.iterPairs_admissible (regularColumns r)
      (phaseWord 16 r).length t (regular_admissible r)
  have hlen := phase16_length r (by omega)
  have hmono (t : Nat) : (phaseWord 16 r).length≤(z t).1 := by
    change (phaseWord 16 r).length≤
      (iterPairs (regularColumns r) (phaseWord 16 r).length t).1
    rw [iter_width (regularColumns r) (phaseWord 16 r).length t (regular_admissible r)]
    omega
  have hwide (t : Nat) : 2≤(z t).1 := by
    have hm := hmono t
    omega
  have hwstep (t : Nat) :
      (z (t+1)).1=(z t).1+carry (z t).2 (z t).1 := by
    exact PaperLowCenters.width_add_carry (z t).2 (z t).1 (ha t)
  have hnext (t : Nat) :
      (z (t+1)).2=nextColumns (z t).2 (z t).1 := by rfl
  have small_outer_no_growth (t : Nat) (ht : (z t).2 0≤8) :
      carry (z t).2 (z t).1=0 := by
    have hg := (outer_two_actual_transition (z t).2 (z t).1 (ha t) (hwide t)).2
    have hb := (ha t).2.2.1 1 (by have hw := hwide t; omega)
    have hd := carry_bounded (z t).2 (z t).1 (ha t).2.2.1
      ((z t).1-2) (by omega)
    unfold outerTwoCarry at hg
    omega
  have hs : 5≤s := by
    have hw : (z (h+5)).1=2*s+4 :=
      (regular_model_return_data r (h+5) s hr he).1
    have hm := hmono (h+5)
    omega
  have h30 : (z (h+2)).2 0=2 := hzero
  have h31 : (z (h+2)).2 1=12 := hone
  have he3 : Lychrel196.orbit (val 10 (W 10 r)) (16+((h+2)+3))=
      val 10 (W 10 s) := by
    simpa only [show (h+2)+3=h+5 by omega] using he
  have hw3 : (z (h+2)).1=2*s+3 := by
    rcases regular_model_return_three_predecessor_prefix r (h+2) s hr he3 with
      hex | h14 | h49 | h414
    · exact hex.2.2
    · have ho : (z (h+2)).2 0=14 := h14.1
      omega
    · have ho : (z (h+2)).2 0=4 := h49.1
      omega
    · have ho : (z (h+2)).2 0=4 := h414.1
      omega
  have hfour :
      (z (h+1)).2 0=1 ∧ (z (h+1)).2 1=6 ∧
        carry (z (h+1)).2 (z (h+1)).1=0 ∧
        (z (h+1)).1=(z (h+2)).1 :=
    regular_model_exceptional_previous_prefix r (h+1) hr hzero hone
  obtain ⟨h40,h41,hg4,hw43⟩ := hfour
  have hw4 : (z (h+1)).1=2*s+3 := hw43.trans hw3
  obtain ⟨_,_,hg5,_⟩ := ExceptionalFifthBoundary.actual_fifth_boundary
    (z h).2 (z h).1 (ha h) (hwide h) h40 h41
  have hw5 : (z h).1=2*s+2 := by
    have hw := hwstep h
    omega
  have hg3 : carry (z (h+2)).2 (z (h+2)).1=0 :=
    small_outer_no_growth (h+2) (by omega)
  have hw2 : (z (h+3)).1=2*s+3 := by
    have hw : (z (h+3)).1=(z (h+2)).1+
        carry (z (h+2)).2 (z (h+2)).1 := hwstep (h+2)
    omega
  have he2 : Lychrel196.orbit (val 10 (W 10 r)) (16+((h+3)+2))=
      val 10 (W 10 s) := by
    simpa only [show (h+3)+2=h+5 by omega] using he
  have hp2 : (z (h+3)).2 0=5 ∧ (z (h+3)).2 1=4 := by
    rcases regular_model_return_two_predecessor_prefix r (h+3) s hr he2 with hn | hg
    · exact ⟨hn.1,hn.2.1⟩
    · have hw : (z (h+3)).1=2*s+2 := hg.2.2
      omega
  have hg2 : carry (z (h+3)).2 (z (h+3)).1=0 :=
    small_outer_no_growth (h+3) (by omega)
  obtain ⟨d,hcan,hrep⟩ := exceptional_regular_representation r (h+3) hr
  have htwo : Lychrel196.step (Lychrel196.step
      (Lychrel196.orbit (val 10 (W 10 r)) (16+(h+3))))=val 10 (W 10 s) := by
    change Lychrel196.orbit (val 10 (W 10 r)) ((16+(h+3))+2)=val 10 (W 10 s)
    simpa only [Nat.add_assoc] using he
  obtain ⟨_,_,_,hroute⟩ :=
    RegularInverseLanguage.regular_two_predecessor_model_language_no_overflow
      (Lychrel196.orbit (val 10 (W 10 r)) (16+(h+3)))
      (z (h+3)).1 s d (z (h+3)).2 hcan hrep (by omega) hg2 htwo
  have ha4 : Admissible (2*s+3) (z (h+1)).2 := by
    simpa only [hw4] using ha (h+1)
  have ha3 : Admissible (2*s+3) (z (h+2)).2 := by
    simpa only [hw3] using ha (h+2)
  have he43 : (z (h+2)).2=nextColumns (z (h+1)).2 (2*s+3) := by
    simpa only [hw4] using hnext (h+1)
  have he32 : (z (h+3)).2=nextColumns (z (h+2)).2 (2*s+3) := by
    simpa only [hw3] using hnext (h+2)
  refine ⟨hw5,?_⟩
  rcases hroute with hroute | hroute
  · have hp := ExceptionalFifth.source_data_of_exceptional_route
      (z h).2 (z (h+1)).2 (z (h+2)).2 (z (h+3)).2
      (z h).1 (2*s+3) s 1 (by omega) hw5 rfl
      (ha h) ha4 ha3 (hnext h) he43 he32
      h40 h41 h30 h31 hp2.1 hp2.2 hroute.1
      (Or.inl ⟨rfl,hroute.2.1,hroute.2.2⟩)
    exact hp.2.2.2
  · have hp := ExceptionalFifth.source_data_of_exceptional_route
      (z h).2 (z (h+1)).2 (z (h+2)).2 (z (h+3)).2
      (z h).1 (2*s+3) s 2 (by omega) hw5 rfl
      (ha h) ha4 ha3 (hnext h) he43 he32
      h40 h41 h30 h31 hp2.1 hp2.2 hroute.1
      (Or.inr ⟨rfl,hroute.2.1,hroute.2.2⟩)
    exact hp.2.2.2

#print axioms regular_model_exceptional_fifth_data
end X07AdaptiveZeros
