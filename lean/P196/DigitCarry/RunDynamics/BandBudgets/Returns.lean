import P196.DigitCarry.RunDynamics.BandBudgets.Cores
import P196.Periodic.Bulk.BulkArithmetic.Examples

/-! REPORT220 Theorem4: bounded endpoint displacement forces the exact
bulk return. The finite threshold is explicit, so the unbounded-family
statement does not assume that the two intervals intersect. -/

namespace PaperBandBudgets

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns
open OverflowCarryNormalization CarryHistory

theorem band_return_value (q : Nat → Nat) (L a b c d s t m D : Nat)
    (ha : Admissible L q) (hab : a<b) (hb : b≤L) (hr : Band q a b s) (hn : s≠9)
    (ht : Band (iterPairs q L m).2 c d t) (hl : c≤a+D) (hh : b≤d+D)
    (hsize : a+2*m+2*D<b) : P196.Agent3.iterPhase m s=t := by
  have hp := protected_core q L a b s m ha hab hb hr hn (by omega)
  have he := hp (a+m+D) (by omega) (by omega)
  have hf := ht (a+m+D) (by omega) (by omega)
  exact he.symm.trans hf

theorem unbounded_band_return (q : Nat → Nat → Nat) (L a b c d : Nat → Nat)
    (s m D : Nat) (ha : ∀ j, Admissible (L j) (q j))
    (hb : ∀ j, b j≤L j) (hr : ∀ j, Band (q j) (a j) (b j) s) (hn : s≠9)
    (ht : ∀ j, Band (iterPairs (q j) (L j) m).2 (c j) (d j) s)
    (hl : ∀ j, c j≤a j+D) (hh : ∀ j, b j≤d j+D)
    (hwide : ∀ B, ∃ j, a j+B<b j) : P196.Agent3.iterPhase m s=s := by
  obtain ⟨j,hj⟩ := hwide (2*m+2*D)
  exact band_return_value (q j) (L j) (a j) (b j) (c j) (d j) s s m D
    (ha j) (by omega) (hb j) (hr j) hn (ht j) (hl j) (hh j) (by omega)

theorem iterPhase_path (s m : Nat) (hs : s≤18) (hn : s≠9) :
    PaperBulkArithmetic.Path 10 s (P196.Agent3.iterPhase m s) m := by
  refine ⟨fun t => P196.Agent3.iterPhase t s,rfl,rfl,?_⟩
  intro t ht
  have hv := iterPhase_regular t s hs hn
  refine ⟨hv.1,?_⟩
  change (if P196.Agent3.iterPhase t s=9 then _ else
    P196.Agent3.iterPhase (t+1) s=PaperBulkArithmetic.phase 10 (P196.Agent3.iterPhase t s))
  rw [if_neg hv.2,PaperBulkArithmetic.decimal_phase_agrees,iterPhase_succ_right]

theorem regular_path_unique (s t m : Nat) (hs : s≤18) (hn : s≠9)
    (h : PaperBulkArithmetic.Path 10 s t m) : t=P196.Agent3.iterPhase m s := by
  obtain ⟨S,h0,hm,hstep⟩ := h
  have hall (k : Nat) (hk : k≤m) : S k=P196.Agent3.iterPhase k s := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      have he := ih (by omega)
      have hv := iterPhase_regular k s hs hn
      have hx := (hstep k (by omega)).2
      rw [he] at hx
      change (if P196.Agent3.iterPhase k s=9 then _ else
        S (k+1)=PaperBulkArithmetic.phase 10 (P196.Agent3.iterPhase k s)) at hx
      rw [if_neg hv.2,PaperBulkArithmetic.decimal_phase_agrees] at hx
      rw [iterPhase_succ_right]
      exact hx
  exact hm.symm.trans (hall m (by omega))

theorem regular_return_iff_path (s m : Nat) (hs : s≤18) (hn : s≠9) :
    P196.Agent3.iterPhase m s=s ↔ PaperBulkArithmetic.Path 10 s s m := by
  constructor
  · intro h
    simpa only [h] using iterPhase_path s m hs hn
  · intro h
    exact (regular_path_unique s s m hs hn h).symm

/-- Complete regular decimal return classification, including both fixed
extremes and every initially odd regular symbol. -/
theorem regular_return_classification (s m : Nat) (hs : s≤18) (hn : s≠9) (hm : 0<m) :
    P196.Agent3.iterPhase m s=s ↔
      s=0 ∨ s=18 ∨
      ((s=6 ∨ s=12) ∧ 2∣m) ∨
      (s∈[2,4,8,10,14,16] ∧ 6∣m) := by
  by_cases hz : s=0
  · subst s
    simp only [iterPhase_extreme m 0 (Or.inl rfl),true_or]
  · by_cases hh : s=18
    · subst s
      simp only [iterPhase_extreme m 18 (Or.inr rfl),true_or,or_true]
    · have hI : PaperBulkArithmetic.Interior 10 s := ⟨by omega,by change s<18; omega,hn⟩
      constructor
      · intro hret
        have hp : PaperBulkArithmetic.Periodic 10 s :=
          ⟨m,hm,(regular_return_iff_path s m hs hn).mp hret⟩
        have he := (PaperBulkArithmetic.decimal_recurrent_values s).mp ⟨hI,hp⟩
        have hd := (PaperBulkArithmetic.decimal_all_returns s m hI hp).1.mp
          ((regular_return_iff_path s m hs hn).mp hret)
        simp only [List.mem_cons,List.not_mem_nil,or_false] at he ⊢
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp_all
      · intro hret
        have he : s∈[2,4,6,8,10,12,14,16] := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hret ⊢
          omega
        have hp := ((PaperBulkArithmetic.decimal_recurrent_values s).mpr he).2
        apply (regular_return_iff_path s m hs hn).mpr
        apply (PaperBulkArithmetic.decimal_all_returns s m hI hp).1.mpr
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hret he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp_all

theorem unbounded_ordered_return_restrictions (q : Nat → Nat → Nat) (L a b c d : Nat → Nat)
    (s m D : Nat) (ha : ∀ j, Admissible (L j) (q j))
    (hb : ∀ j, b j≤L j) (hr : ∀ j, Band (q j) (a j) (b j) s) (hn : s≠9)
    (ht : ∀ j, Band (iterPairs (q j) (L j) m).2 (c j) (d j) s)
    (hl : ∀ j, c j≤a j+D) (hh : ∀ j, b j≤d j+D)
    (hwide : ∀ B, ∃ j, a j+B<b j) (hm : 0<m) :
    s%2=0 ∧ (s=0 ∨ s=18 ∨ ((s=6 ∨ s=12) ∧ 2∣m) ∨
      (s∈[2,4,8,10,14,16] ∧ 6∣m)) := by
  have he := unbounded_band_return q L a b c d s m D ha hb hr hn ht hl hh hwide
  obtain ⟨j,hj⟩ := hwide 0
  have hs : s≤18 := by
    simpa only [hr j (a j) (by omega) (by omega)] using (ha j).2.2.1 (a j) (by have := hb j; omega)
  exact ⟨by have hh := iterPhase_even m s hm; omega,
    (regular_return_classification s m hs hn hm).mp he⟩

theorem unordered_pair_restrictions (s m : Nat)
    (hs : PaperBulkArithmetic.Interior 10 s) (hm : 0<m) :
    (P196.Agent3.iterPhase m s=s ∨ P196.Agent3.iterPhase m s=18-s) ↔
      (s=6 ∨ s=12) ∨ (s∈[2,4,8,10,14,16] ∧ 3∣m) := by
  have h18 : s<18 := hs.2.1
  have hn := hs.2.2
  constructor
  · intro he
    have hpar := iterPhase_even m s hm
    have hev : s%2=0 := by rcases he with he | he <;> omega
    have hmem : s∈[2,4,6,8,10,12,14,16] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      have hp := hs.1
      omega
    have hp := ((PaperBulkArithmetic.decimal_recurrent_values s).mpr hmem).2
    have hpair : PaperBulkArithmetic.PairReturn 10 s m := by
      rcases he with he | he
      · exact Or.inl ((regular_return_iff_path s m (by omega) hn).mp he)
      · right
        simpa only [he] using iterPhase_path s m (by omega) hn
    have hd := (PaperBulkArithmetic.decimal_all_returns s m hs hp).2.mp hpair
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem ⊢
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
  · intro he
    have hmem : s∈[2,4,6,8,10,12,14,16] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he ⊢
      omega
    have hp := ((PaperBulkArithmetic.decimal_recurrent_values s).mpr hmem).2
    have hd : (if s%3=0 then 1 else 3)∣m := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hmem he
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
    rcases (PaperBulkArithmetic.decimal_all_returns s m hs hp).2.mpr hd with h | h
    · exact Or.inl (regular_path_unique s s m (by omega) hn h).symm
    · exact Or.inr (regular_path_unique s (18-s) m (by omega) hn h).symm

#print axioms PaperBandBudgets.band_return_value
#print axioms PaperBandBudgets.unbounded_band_return
#print axioms PaperBandBudgets.regular_return_classification
#print axioms PaperBandBudgets.unbounded_ordered_return_restrictions
#print axioms PaperBandBudgets.unordered_pair_restrictions

end PaperBandBudgets
