import P196.Periodic.UniformFamilies.RegularNoReturn.Table
import P196.Periodic.Bulk.BulkArithmetic.Ordinary
import P196.Nondecimal.GeneralBase.NumericSemantics.DecimalCompatibility
import P196.Dynamics.RepunitQuotients.Predecessors.DecimalBridge
import P196.Dynamics.ProtectedFamilies.DigitSplit.NormalizedSafety

/-! Compatibility of the existing ordinary numeral semantics. The list
family and the actual quotient-carry interval theorem concern the same
ordinary integers, canonical widths, and column sums. -/

namespace PaperRegularNoReturn

open Agent120.Neutral PaperRegularFamily

def digitAt (D : List Nat) (i : Nat) : Nat := (D[i]?).getD 0

theorem list_value (b : Nat) (D : List Nat) :
    Agent422BaseDigits.value b (digitAt D) D.length=val b D := by
  induction D with
  | nil => rfl
  | cons d D ih =>
      rw [List.length_cons,Agent422BaseDigits.value_shift]
      have he : (fun i => digitAt (d::D) (i+1))=digitAt D := by funext i; rfl
      rw [he,ih]
      rfl

theorem list_canonical (b : Nat) (D : List Nat) (hne : D≠[]) (hc : Canonical b D) :
    Agent422BaseDigits.Canonical b (val b D) (digitAt D) D.length := by
  have hlen : 0<D.length := by cases D <;> simp_all
  refine ⟨hlen,?_,?_,(list_value b D).symm⟩
  · intro i hi
    simp only [digitAt,List.getElem?_eq_getElem hi,Option.getD_some]
    exact hc.1 _ (List.getElem_mem hi)
  · have hi : D.length-1<D.length := by omega
    have hl : D.getLast?=some D[D.length-1] := by
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem hi]
    have hn : D[D.length-1]≠0 := by
      intro hz
      exact hc.2 (by rw [hl,hz])
    simp only [digitAt,List.getElem?_eq_getElem hi,Option.getD_some]
    omega

theorem columnSum_list (D : List Nat) (i : Nat) (hi : i<D.length) :
    Agent422BaseDigits.columnSum (digitAt D) D.length i=digitAt (pairs D) i := by
  simpa only [Agent422DecimalCompatibility.columnSum_eq,
    P196.Agent3.OverflowHorizon.digitColumn,digitAt,Agent8.pair,
    Agent8.zipAdd_eq_zipWith,pairs] using P196.Agent3.OverflowHorizon.digitColumn_pair D i hi

theorem ordinary_orbit_eq (n t : Nat) :
    Agent422BaseDigits.orbit 10 (by decide) n t=orbit 10 n t := by
  rw [Agent422DecimalCompatibility.orbit_eq,PaperX07Predecessors.decimal_orbit_eq]

theorem canonical_columns_unique (n : Nat) (d e : Nat → Nat) (L M : Nat)
    (hd : Agent422BaseDigits.Canonical 10 n d L)
    (he : Agent422BaseDigits.Canonical 10 n e M) :
    L=M ∧ ∀ i, i<L → Agent422BaseDigits.columnSum d L i=Agent422BaseDigits.columnSum e M i := by
  have hL := DecimalQuantitativeMass.decimalLength_of_canonical n d L
    ((Agent422DecimalCompatibility.canonical_iff n d L).mp hd)
  have hM := DecimalQuantitativeMass.decimalLength_of_canonical n e M
    ((Agent422DecimalCompatibility.canonical_iff n e M).mp he)
  have hLM : L=M := hL.symm.trans hM
  have he' : Agent422BaseDigits.Canonical 10 n e L := by rw [hLM]; exact he
  refine ⟨hLM,?_⟩
  have hv := Agent422BaseDigits.value_injective 10 (by omega) d e L hd.2.1 he'.2.1
    (hd.2.2.2.symm.trans he'.2.2.2)
  intro i hi
  rw [←hLM]
  unfold Agent422BaseDigits.columnSum Agent422BaseDigits.reflected
  rw [hv i hi,hv (L-1-i) (by omega)]

theorem phase_nonempty (t r : Nat) (ht : t≤16) : phaseWord t r≠[] := by
  have h := (source_data ⟨t,by omega⟩).1.2.2.2.1
  intro he
  simp only [phaseWord,Row.word,band,List.append_eq_nil_iff] at he
  exact h he.2.2.2.2

theorem phase_actual_canonical (t r : Nat) (ht : t≤16) :
    Agent422BaseDigits.Canonical 10 (val 10 (phaseWord t r))
      (digitAt (phaseWord t r)) (phaseWord t r).length :=
  list_canonical 10 _ (phase_nonempty t r ht) (phase_canonical t r ht)

end PaperRegularNoReturn

#print axioms PaperRegularNoReturn.phase_actual_canonical
