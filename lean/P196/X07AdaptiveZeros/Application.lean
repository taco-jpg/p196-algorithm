import P196.X07AdaptiveZeros.Trajectory
import P196.PaperRegularNoReturn.Values

/-! Adaptive zero-gap obstruction for the original X07 landing family.
The phase16 table, numeric family, canonical bridges, and target zero-column
classification are imported. The actual gap is not assumed to remain nonempty
forever; nonemptiness at the specified time is the exact application premise. -/
namespace X07AdaptiveZeros

open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

/-- Shared target comparison. Canonical width alone excludes the small
target parameters, so no separate lower bound on s is necessary. -/
theorem not_regular_of_internal_zero (n r s L i : Nat) (d : Nat → Nat)
    (hc : DecimalDigits.Canonical n d L) (hL : 2*r+10≤L)
    (hlo : 2≤i) (hhi : i<r) (hz : DecimalDigits.columnSum d L i=0) :
    n≠val 10 (W 10 s) := by
  intro heq
  rw [heq] at hc
  have ht : Agent422BaseDigits.Canonical 10 (val 10 (W 10 s))
      (digitAt (W 10 s)) (W 10 s).length :=
    list_canonical 10 _
      (by rw [←phase_zero s]; exact phase_nonempty 0 s (by omega))
      (W_canonical 10 s (by omega))
  have hu := canonical_columns_unique (val 10 (W 10 s)) d (digitAt (W 10 s))
    L (W 10 s).length
    ((Agent422DecimalCompatibility.canonical_iff _ _ _).mpr hc) ht
  have htarget := W_length s
  have hslarge : r+3≤s := by omega
  have hiL : i<L := by omega
  have hiW : i<(W 10 s).length := by omega
  have hz' : Agent422BaseDigits.columnSum d L i=0 := by
    simpa only [Agent422DecimalCompatibility.columnSum_eq] using hz
  have hzW : digitAt (pairs (W 10 s)) i=0 :=
    ((hu.2 i hiL).trans (columnSum_list _ i hiW)).symm.trans hz'
  have hpositions := (W_zero_positions s i (by omega) hiW).mp hzW
  omega

def regularColumns (r : Nat) : Nat → Nat :=
  digitAt (pairs (phaseWord 16 r))

def regularGap (r h : Nat) : Nat×Nat :=
  gapBounds (regularColumns r) (phaseWord 16 r).length 8 r h

/-- The adaptive interval is a zero interval in the actual canonical numeral
at time16+h, with the original phase16 width retained as a lower bound. -/
theorem regular_gap_representation (r h : Nat) (hr : 20≤r) :
    ∃ d L, DecimalDigits.Canonical
      (Lychrel196.orbit (val 10 (W 10 r)) (16+h)) d L ∧
      2*r+10≤L ∧ PaperBandBudgets.Band (DecimalDigits.columnSum d L)
        (regularGap r h).1 (regularGap r h).2 0 := by
  let D := phaseWord 16 r
  have hlen : D.length=2*r+10 := phase16_length r (by omega)
  have hcan : DecimalDigits.Canonical (val 10 D) (digitAt D) D.length :=
    (Agent422DecimalCompatibility.canonical_iff _ _ _).mp
      (phase_actual_canonical 16 r (by omega))
  have hrep : ∀ i, i<D.length →
      DecimalDigits.columnSum (digitAt D) D.length i=regularColumns r i := by
    intro i hi
    simpa only [regularColumns,Agent422DecimalCompatibility.columnSum_eq] using
      columnSum_list D i hi
  have hzero : PaperBandBudgets.Band (regularColumns r) 8 r 0 := by
    intro i hlo hii
    exact phase16_zero_columns r i hr hlo hii
  have ha := NormalizationBridge.admissible_congr D.length
    (DecimalDigits.columnSum (digitAt D) D.length) (regularColumns r)
    (NormalizationBridge.canonical_admissible (val 10 D) (digitAt D) D.length hcan)
    hrep
  obtain ⟨d,hc,hz⟩ := ordinary_zero_gap (val 10 D) (digitAt D) (regularColumns r)
    D.length 8 r h hcan hrep (by omega) hzero
  have hw := PaperBandBudgets.iter_width (regularColumns r) D.length h ha
  have hnum : Lychrel196.orbit (val 10 D) h=
      Lychrel196.orbit (val 10 (W 10 r)) (16+h) := by
    simp only [PaperX07Predecessors.decimal_orbit_eq]
    rw [orbit_add,sixteen_step_table r 16 hr (by omega)]
  rw [hnum] at hc
  refine ⟨d,_,hc,by omega,?_⟩
  exact hz

/-- One surviving zero already excludes every target W(s), s>=2. The
canonical width forces the target's two exceptional zero positions outside
the entire tracked interval. This is a return obstruction, not an assertion
that the interval survives at every time or that the source is Lychrel. -/
theorem regular_no_return_of_gap (r h s : Nat) (hr : 20≤r)
    (hgap : (regularGap r h).1<(regularGap r h).2) :
    Lychrel196.orbit (val 10 (W 10 r)) (16+h)≠val 10 (W 10 s) := by
  obtain ⟨d,L,hc,hL,hzero⟩ := regular_gap_representation r h hr
  have hlo : 8≤(regularGap r h).1 :=
    gapBounds_lower (regularColumns r) (phaseWord 16 r).length 8 r h
  have hhi : (regularGap r h).2≤r :=
    gapBounds_upper (regularColumns r) (phaseWord 16 r).length 8 r h
  exact not_regular_of_internal_zero _ r s L (regularGap r h).1 d hc hL
    (by omega) (by omega) (hzero _ (Nat.le_refl _) hgap)

/-- The same adaptive obstruction in the established explicit integer
formula N(r)=11*10^r*(10^(r+2)-1). -/
theorem integer_no_return_of_gap (r h s : Nat) (hr : 20≤r)
    (hgap : (regularGap r h).1<(regularGap r h).2) :
    Lychrel196.orbit (11*10^r*(10^(r+2)-1)) (16+h)≠
      11*10^s*(10^(s+2)-1) := by
  rw [←W_value r,←W_value s]
  exact regular_no_return_of_gap r h s hr hgap

#print axioms not_regular_of_internal_zero
#print axioms regular_gap_representation
#print axioms regular_no_return_of_gap
#print axioms integer_no_return_of_gap
end X07AdaptiveZeros
