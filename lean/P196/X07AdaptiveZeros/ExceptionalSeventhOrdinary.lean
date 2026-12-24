import P196.X07AdaptiveZeros.ExceptionalFifthRouteData
import P196.X07AdaptiveZeros.ExceptionalHigherPrefix
import P196.X07AdaptiveZeros.ExceptionalSeventhZeroPairRoute
import P196.X07AdaptiveZeros.SeventhZeroPairCharge

/-! Ordinary application of the complete seventh-overflow zero-pair
certificate. Six rows are projections of the same actual iterPairs path.
The given exceptional third prefix and seventh overflow remain explicit.
No extra time or target-size premise is added to the relative-time API. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open PaperBandBudgets Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open RegularInverseLanguage N152CarrySeparation.NeutralRunInverse
set_option Elab.async false

theorem regular_model_exceptional_seventh_overflow_data (r h s : Nat)
    (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+7))=val 10 (W 10 s))
    (hzero : (iterPairs (regularColumns r) (phaseWord 16 r).length (h+4)).2 0=2)
    (hone : (iterPairs (regularColumns r) (phaseWord 16 r).length (h+4)).2 1=12)
    (hg7 : carry (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=1) :
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+1 ∧
    ∀ i, 2≤i → i+1<s →
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 i=0 →
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).2 (i+1)≠0 := by
  let z := iterPairs (regularColumns r) (phaseWord 16 r).length
  change (z h).1=2*s+1 ∧
    ∀ i, 2≤i → i+1<s → (z h).2 i=0 → (z h).2 (i+1)≠0
  change carry (z h).2 (z h).1=1 at hg7
  have ha (t : Nat) : Admissible (z t).1 (z t).2 :=
    iterPairs_admissible (regularColumns r) (phaseWord 16 r).length t
      (regular_admissible r)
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
      (z (t+1)).1=(z t).1+carry (z t).2 (z t).1 :=
    PaperLowCenters.width_add_carry (z t).2 (z t).1 (ha t)
  have hnext (t : Nat) :
      (z (t+1)).2=nextColumns (z t).2 (z t).1 := by rfl
  have he5 : Lychrel196.orbit (val 10 (W 10 r)) (16+((h+2)+5))=
      val 10 (W 10 s) := by
    simpa only [show (h+2)+5=h+7 by omega] using he
  have hzero5 :
      (iterPairs (regularColumns r) (phaseWord 16 r).length ((h+2)+2)).2 0=2 := by
    simpa only [show (h+2)+2=h+4 by omega] using hzero
  have hone5 :
      (iterPairs (regularColumns r) (phaseWord 16 r).length ((h+2)+2)).2 1=12 := by
    simpa only [show (h+2)+2=h+4 by omega] using hone
  have hdata := regular_model_exceptional_fifth_route_data
    r (h+2) s hr he5 hzero5 hone5
  change (z (h+2)).1=2*s+2 ∧ (z (h+3)).1=2*s+3 ∧
    (z (h+4)).1=2*s+3 ∧ (z (h+5)).1=2*s+3 ∧
    (z (h+2)).2 0=10 ∧ (z (h+2)).2 1=14 ∧
      carry (z (h+2)).2 ((z (h+2)).1-2)=0 ∧
    (z (h+3)).2 0=1 ∧ (z (h+3)).2 1=6 ∧
    (z (h+4)).2 0=2 ∧ (z (h+4)).2 1=12 ∧
    (z (h+5)).2 0=5 ∧ (z (h+5)).2 1=4 ∧
    ∃ phase, Route 1 (interval (z (h+5)).2 2 (s-2)) phase ∧
      ((phase=1 ∧ (z (h+5)).2 s=14 ∧ (z (h+5)).2 (s+1)=8) ∨
       (phase=2 ∧ (z (h+5)).2 s=13 ∧ (z (h+5)).2 (s+1)=18)) at hdata
  obtain ⟨hw5,hw4,hw3,hw2,h50,h51,hh5,h40,h41,h30,h31,h20,h21,
    phase,hroute,hend⟩ := hdata
  obtain ⟨h60,h61,hg6,hl6,hh6⟩ :=
    ExceptionalHigherPrefix.actual_sixth_boundary
      (z (h+1)).2 (z (h+1)).1 (ha (h+1)) (hwide (h+1)) h50 h51
  have hw6 : (z (h+1)).1=2*s+2 := by
    have hw : (z (h+2)).1=(z (h+1)).1+
      carry (z (h+1)).2 (z (h+1)).1 := hwstep (h+1)
    omega
  have hw7 : (z h).1=2*s+1 := by
    have hw := hwstep h
    omega
  have hs : 2≤s := by
    have hm := hmono h
    omega
  have ha6 : Admissible (2*s+2) (z (h+1)).2 := by
    simpa only [hw6] using ha (h+1)
  have ha5 : Admissible (2*s+2) (z (h+2)).2 := by
    simpa only [hw5] using ha (h+2)
  have ha4 : Admissible (2*s+3) (z (h+3)).2 := by
    simpa only [hw4] using ha (h+3)
  have ha3 : Admissible (2*s+3) (z (h+4)).2 := by
    simpa only [hw3] using ha (h+4)
  have he65 : (z (h+2)).2=nextColumns (z (h+1)).2 (2*s+2) := by
    simpa only [hw6] using hnext (h+1)
  have he54 : (z (h+3)).2=nextColumns (z (h+2)).2 (2*s+2) := by
    simpa only [hw5] using hnext (h+2)
  have he43 : (z (h+4)).2=nextColumns (z (h+3)).2 (2*s+3) := by
    simpa only [hw4] using hnext (h+3)
  have he32 : (z (h+5)).2=nextColumns (z (h+4)).2 (2*s+3) := by
    simpa only [hw3] using hnext (h+4)
  refine ⟨hw7,?_⟩
  exact ExceptionalSeventhZeroPair.actual_no_adjacent_zero_of_exceptional_route
    (z h).2 (z (h+1)).2 (z (h+2)).2
    (z (h+3)).2 (z (h+4)).2 (z (h+5)).2
    (z h).1 (2*s+2) (2*s+3) s phase hs hw7 rfl rfl
    (ha h) ha6 ha5 ha4 ha3 (hnext h) he65 he54 he43 he32 hg7
    h40 h41 h30 h31 h20 h21 hroute hend

/-- The no-adjacent-zero statement applies to the tracked gap because its
upper endpoint never exceedsr, while actual width forcesr<s. -/
theorem regular_model_exceptional_seventh_overflow_gap (r h s : Nat)
    (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+7))=val 10 (W 10 s))
    (hzero : (iterPairs (regularColumns r) (phaseWord 16 r).length (h+4)).2 0=2)
    (hone : (iterPairs (regularColumns r) (phaseWord 16 r).length (h+4)).2 1=12)
    (hg7 : carry (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=1) :
    (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=2*s+1 ∧
      gapLength (regularGap r h)≤1 := by
  obtain ⟨hw,hno⟩ :=
    regular_model_exceptional_seventh_overflow_data r h s hr he hzero hone hg7
  have hlen := phase16_length r (by omega)
  have hmono := iter_width (regularColumns r) (phaseWord 16 r).length h
    (regular_admissible r)
  exact ⟨hw,regular_gap_le_one_of_no_adjacent_zero r h s hr (by omega) hno⟩

theorem regular_exceptional_seventh_overflow_charge (r h s : Nat)
    (hr : 20≤r)
    (he : Lychrel196.orbit (val 10 (W 10 r)) (16+(h+7))=val 10 (W 10 s))
    (hzero : (iterPairs (regularColumns r) (phaseWord 16 r).length (h+4)).2 0=2)
    (hone : (iterPairs (regularColumns r) (phaseWord 16 r).length (h+4)).2 1=12)
    (hg7 : carry (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
      (iterPairs (regularColumns r) (phaseWord 16 r).length h).1=1) :
    41*r+100≤34*s := by
  obtain ⟨hw,hno⟩ :=
    regular_model_exceptional_seventh_overflow_data r h s hr he hzero hone hg7
  exact regular_front_pair_no_adjacent_zero_charge r h s hr hw hno

/-- This original-clock consumer still explicitly assumes both the
exceptional third prefix and the seventh predecessor's actual overflow. -/
theorem regular_return_exceptional_seventh_overflow_charge (r m s : Nat)
    (hr : 20≤r) (hm : 1≤m) (hs : 2≤s)
    (he : Lychrel196.orbit (val 10 (W 10 r)) m=val 10 (W 10 s))
    (hzero : (iterPairs (regularColumns r) (phaseWord 16 r).length (m-19)).2 0=2)
    (hone : (iterPairs (regularColumns r) (phaseWord 16 r).length (m-19)).2 1=12)
    (hg7 : carry (iterPairs (regularColumns r) (phaseWord 16 r).length (m-23)).2
      (iterPairs (regularColumns r) (phaseWord 16 r).length (m-23)).1=1) :
    41*r+100≤34*s := by
  have heInt : Lychrel196.orbit (11*10^r*(10^(r+2)-1)) m=
      11*10^s*(10^(s+2)-1) := by
    simpa only [W_value] using he
  have htime := return_time_bound r m s hr hm hs heInt
  have hclock : 16+((m-23)+7)=m := by omega
  have hindex : (m-23)+4=m-19 := by omega
  apply regular_exceptional_seventh_overflow_charge r (m-23) s hr
  · simpa only [hclock] using he
  · simpa only [hindex] using hzero
  · simpa only [hindex] using hone
  · exact hg7

#print axioms regular_model_exceptional_seventh_overflow_data
#print axioms regular_model_exceptional_seventh_overflow_gap
#print axioms regular_exceptional_seventh_overflow_charge
#print axioms regular_return_exceptional_seventh_overflow_charge
end X07AdaptiveZeros
