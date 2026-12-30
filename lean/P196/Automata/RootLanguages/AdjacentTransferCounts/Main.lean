import P196.Automata.RootLanguages.AdjacentTransferCounts.Formulas
import P196.Automata.RootLanguages.AdjacentTransferCounts.Realization
import P196.Automata.RootLanguages.AdjacentTransferCounts.Characteristic

/-! Complete all-repetition four/five-column counts, with literal
source and TStep realizations and independently derived matrix weights. -/
namespace P196.PaperAdjacentTransferCounts

open PaperAdjacentOnes PaperAdjacentCounts

theorem exact_four_count (k : Nat) (hk : 0 < k) :
    (fourHistories k).Nodup ∧ (∀ h, h ∈ fourHistories k ↔ FourHistory k h) ∧
      (fourHistories k).length=4^k+fourthT k :=
  ⟨fourModel.histories_nodup k,mem_fourHistories k hk,four_history_count_formula k hk⟩

theorem exact_five_count (k : Nat) (hk : 0 < k) :
    (fiveHistories k).Nodup ∧ (∀ h, h ∈ fiveHistories k ↔ FiveHistory k h) ∧
      (fiveHistories k).length=if k%2=0 then 2*6^(k/2) else 0 :=
  ⟨fiveModel.histories_nodup k,mem_fiveHistories k hk,five_history_count_formula k hk⟩

theorem four_history_exists (k : Nat) (hk : 0 < k) : ∃ h, FourHistory k h := by
  have hl := four_history_count_formula k hk
  have hp : 0 < 4^k := Nat.pow_pos (by decide)
  cases he : fourHistories k with
  | nil => rw [he] at hl; simp only [List.length_nil] at hl; omega
  | cons h hs => exact ⟨h,(mem_fourHistories k hk h).mp (by rw [he]; simp)⟩

theorem five_history_exists_iff (k : Nat) (hk : 0 < k) :
    (∃ h, FiveHistory k h) ↔ k%2=0 := by
  constructor
  · rintro ⟨h,hh⟩
    by_cases he : k%2=0
    · exact he
    · exact False.elim (no_five_odd k hk he hh)
  · intro heven
    have hl := five_history_count_formula k hk
    rw [if_pos heven] at hl
    have hp : 0 < 6^(k/2) := Nat.pow_pos (by decide)
    cases he : fiveHistories k with
    | nil => rw [he] at hl; simp only [List.length_nil] at hl; omega
    | cons h hs => exact ⟨h,(mem_fiveHistories k hk h).mp (by rw [he]; simp)⟩

theorem source_four_exists (k : Nat) (hk : 0 < k) :
    Nonempty (SourcePrefix (5*k) 4 overflow) := by
  obtain ⟨h,hh⟩ := four_history_exists k hk
  obtain ⟨P,_⟩ := source_four_realization k hk ((mem_fourHistories k hk h).mpr hh)
  exact ⟨P⟩

theorem source_five_exists_iff (k : Nat) (hk : 0 < k) :
    Nonempty (SourcePrefix (5*k) 5 overflow) ↔ k%2=0 := by
  constructor
  · rintro ⟨P⟩
    exact (five_history_exists_iff k hk).mp ⟨packFive P.toPorts,packFive_history P.toPorts hk (by decide)⟩
  · intro he
    obtain ⟨h,hh⟩ := (five_history_exists_iff k hk).mpr he
    obtain ⟨P,_⟩ := source_five_realization k hk ((mem_fiveHistories k hk h).mpr hh)
    exact ⟨P⟩

theorem actual_five_exists_iff (k : Nat) (hk : 0 < k) :
    Nonempty (Prefix (5*k) 5 overflow) ↔ k%2=0 := by
  constructor
  · rintro ⟨P⟩
    exact (five_history_exists_iff k hk).mp ⟨packFive (actualPorts P),
      packFive_history (actualPorts P) hk (by decide)⟩
  · intro he
    obtain ⟨h,hh⟩ := (five_history_exists_iff k hk).mpr he
    exact ⟨(fivePrefix k h hh).toActual⟩

#print axioms mem_fourEdges
#print axioms mem_fiveEdges
#print axioms four_weights
#print axioms five_weights
#print axioms openFour_split
#print axioms openFive_split
#print axioms openFour_join
#print axioms openFive_join
#print axioms exact_four_trace_count
#print axioms exact_five_trace_count
#print axioms exact_four_count
#print axioms exact_five_count
#print axioms four_characteristic_factorization
#print axioms five_characteristic_factorization
#print axioms four_pack_roundtrip
#print axioms five_pack_roundtrip
#print axioms source_prefix_four_counted
#print axioms source_prefix_five_counted
#print axioms source_four_realization
#print axioms source_five_realization
#print axioms actual_prefix_four_counted
#print axioms actual_prefix_five_counted
#print axioms no_five_odd
#print axioms four_history_exists
#print axioms five_history_exists_iff
#print axioms source_four_exists
#print axioms source_five_exists_iff
#print axioms actual_five_exists_iff

end P196.PaperAdjacentTransferCounts
