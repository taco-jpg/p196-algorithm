import P196.X07AdaptiveZeros.Application

/-! A concrete obstruction to extending the zero-column criterion forever.
This is a finite actual X07 orbit calculation, not a Lychrel witness or a
return to the X07 family. The exact canonical row has no zero pair sum. -/
namespace X07AdaptiveZeros
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def zeroFreeNumber : Nat := 1089120321578202897693360577428824776163286798212776222921890
def zeroFreeDigits (i : Nat) : Nat := ([0,9,8,1,2,9,2,2,2,6,7,7,2,1,2,8,9,7,6,8,2,3,6,1,6,7,7,4,2,8,8,2,4,7,7,5,0,6,3,3,9,6,7,9,8,2,0,2,8,7,5,1,2,3,0,2,1,9,8,0,1][i]?).getD 0

theorem zero_free_row_value :
    Lychrel196.orbit (11*10^20*(10^22-1)) 39=zeroFreeNumber := by
  decide +kernel

private theorem zeroFree_digits_bounded : ∀ i : Fin 61, zeroFreeDigits i.val≤9 := by
  decide

private theorem zeroFree_columns_positive :
    ∀ i : Fin 61, 0<DecimalDigits.columnSum zeroFreeDigits 61 i.val := by decide

theorem zero_free_canonical : DecimalDigits.Canonical zeroFreeNumber zeroFreeDigits 61 := by
  refine ⟨by decide,?_,by decide,by decide⟩
  intro i hi
  exact zeroFree_digits_bounded ⟨i,hi⟩

theorem no_zero_column_at_39 (d : Nat → Nat) (L : Nat)
    (hc : DecimalDigits.Canonical
      (Lychrel196.orbit (11*10^20*(10^22-1)) 39) d L) :
    ∀ i, i<L → DecimalDigits.columnSum d L i≠0 := by
  rw [zero_free_row_value] at hc
  have hu := canonical_columns_unique zeroFreeNumber d zeroFreeDigits L 61
    ((Agent422DecimalCompatibility.canonical_iff _ _ _).mpr hc)
    ((Agent422DecimalCompatibility.canonical_iff _ _ _).mpr zero_free_canonical)
  intro i hi hz
  have he : DecimalDigits.columnSum d L i=DecimalDigits.columnSum zeroFreeDigits 61 i := by
    simpa only [Agent422DecimalCompatibility.columnSum_eq] using hu.2 i hi
  have hp : 0<DecimalDigits.columnSum zeroFreeDigits 61 i :=
    zeroFree_columns_positive ⟨i,by omega⟩
  rw [←he,hz] at hp
  exact Nat.lt_irrefl 0 hp

theorem not_alltime_zero_criterion :
    ¬(∀ t, 16≤t → ∃ d L,
      DecimalDigits.Canonical (Lychrel196.orbit (11*10^20*(10^22-1)) t) d L ∧
      ∃ i, i<L ∧ DecimalDigits.columnSum d L i=0) := by
  intro hall
  obtain ⟨d,L,hc,i,hi,hz⟩ := hall 39 (by omega)
  exact no_zero_column_at_39 d L hc i hi hz

#print axioms zero_free_row_value
#print axioms zero_free_canonical
#print axioms no_zero_column_at_39
#print axioms not_alltime_zero_criterion
end X07AdaptiveZeros

