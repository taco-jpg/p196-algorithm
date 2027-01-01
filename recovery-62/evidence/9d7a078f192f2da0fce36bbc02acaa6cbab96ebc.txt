import P196.DigitCarry.RunDynamics.BandBudgets.Reset
import P196.DigitCarry.Centres.CompanionRuns.Balance
import P196.Bands.Complementary.LocalPhaseArithmetic.BulkPhase

/-! Sharp protected-core propagation in actual decimal dynamics. The
overflow count is the sum of computed terminal carries, not an itinerary
supplied as a hypothesis. The guarantee is conditional only on the
displayed protected interval remaining nonempty. -/

namespace PaperBandBudgets

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns
open OverflowCarryNormalization CarryHistory

abbrev overflows (q : Nat → Nat) (L m : Nat) : Nat := sumN (clockAt q L) m

theorem phase_eq_F (s : Nat) (hn : s≠9) : P196.Agent3.phase s=F s := by
  unfold P196.Agent3.phase P196.Agent3.bulkDigit F base kap
  split <;> split <;> omega

theorem F_regular (s : Nat) (hs : s≤18) (hn : s≠9) :
    F s≤18 ∧ F s≠9 ∧ F s%2=0 := by
  have _ := hn
  unfold F base kap
  split <;> omega

theorem iterPhase_succ_right (m s : Nat) :
    P196.Agent3.iterPhase (m+1) s=P196.Agent3.phase (P196.Agent3.iterPhase m s) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => exact ih (P196.Agent3.phase s)

theorem iterPhase_regular (m s : Nat) (hs : s≤18) (hn : s≠9) :
    P196.Agent3.iterPhase m s≤18 ∧ P196.Agent3.iterPhase m s≠9 := by
  induction m with
  | zero => exact ⟨hs,hn⟩
  | succ m ih =>
    rw [iterPhase_succ_right,phase_eq_F _ ih.2]
    exact ⟨(F_regular _ ih.1 ih.2).1,(F_regular _ ih.1 ih.2).2.1⟩

theorem iterPhase_even (m s : Nat) (hm : 0<m) : P196.Agent3.iterPhase m s%2=0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m≠0)
  rw [iterPhase_succ_right]
  exact P196.Agent3.phase_even _

theorem iterPhase_extreme (m s : Nat) (hs : s=0 ∨ s=18) :
    P196.Agent3.iterPhase m s=s := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iterPhase_succ_right,ih]
    rcases hs with rfl | rfl <;> rfl

/-- The sharp one-step interval is `[a+1,b-1+ε)`. Exterior coefficients
may be arbitrary, including neutral nines. -/
theorem protected_step (q : Nat → Nat) (L a b s : Nat) (ha : Admissible L q)
    (hab : a<b) (hb : b≤L) (hr : Band q a b s) (hn : s≠9) :
    Band (nextColumns q L) (a+1) (b-1+carry q L) (F s) := by
  have hs : s≤18 := by simpa only [hr a (by omega) hab] using ha.2.2.1 a (by omega)
  have hx := carry_bounded q L ha.2.2.1 a (by omega)
  have hy := carry_bounded q L ha.2.2.1 (L-b) (by omega)
  have hc := carry_bounded q L ha.2.2.1 L (by omega)
  intro i hi hj
  by_cases hg : carry q L=0
  · have hh := reflected_run_no_overflow q L a b s ha hab hb hr hg i (by omega) (by omega)
    rw [runDigit_regular s _ hs hn hx,runDigit_regular s _ hs hn hy] at hh
    simp only [if_neg (by omega : i≠a),if_neg (by omega : i+1≠b),Int.add_zero] at hh
    unfold F
    omega
  · have hg1 : carry q L=1 := by omega
    have hh := reflected_run_overflow q L a b s ha hab hb hr hg1 i (by omega) (by omega)
    rw [runDigit_regular s _ hs hn hx,runDigit_regular s _ hs hn hy] at hh
    unfold F
    omega

theorem clock_bit (q : Nat → Nat) (L t : Nat) (ha : Admissible L q) :
    clockAt q L t≤1 := by
  have hh := iterPairs_admissible q L t ha
  exact carry_bounded _ _ hh.2.2.1 _ (Nat.le_refl _)

theorem overflows_le (q : Nat → Nat) (L m : Nat) (ha : Admissible L q) :
    overflows q L m≤m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    have hc := clock_bit q L m ha
    change overflows q L m+clockAt q L m≤m+1
    omega

theorem iter_width (q : Nat → Nat) (L m : Nat) (ha : Admissible L q) :
    (iterPairs q L m).1=L+overflows q L m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change nextWidth (iterPairs q L m).2 (iterPairs q L m).1=
      L+(sumN (clockAt q L) m+clockAt q L m)
    rw [PaperLowCenters.width_add_carry _ _ (iterPairs_admissible q L m ha)]
    change (iterPairs q L m).1+clockAt q L m=L+(overflows q L m+clockAt q L m)
    omega

/-- Every nonempty sharp core has exactly the source scalar label `F^m(s)`.
No reset-only condition is imposed on the rest of any intermediate word. -/
theorem protected_core (q : Nat → Nat) (L a b s m : Nat) (ha : Admissible L q)
    (hab : a<b) (hb : b≤L) (hr : Band q a b s) (hn : s≠9)
    (hsize : a+2*m<b+overflows q L m) :
    Band (iterPairs q L m).2 (a+m) (b+overflows q L m-m)
      (P196.Agent3.iterPhase m s) := by
  have hs : s≤18 := by simpa only [hr a (by omega) hab] using ha.2.2.1 a (by omega)
  induction m with
  | zero => simpa only [iterPairs,P196.Agent3.iterPhase,overflows,sumN,
      Nat.add_zero,Nat.sub_zero] using hr
  | succ m ih =>
    have hc := clock_bit q L m ha
    have hk := overflows_le q L m ha
    have hw := iter_width q L m ha
    have hnext : overflows q L (m+1)=overflows q L m+clockAt q L m := rfl
    rw [hnext] at hsize ⊢
    have hp : a+2*m<b+overflows q L m := by omega
    have hn' := iterPhase_regular m s hs hn
    have hh := protected_step (iterPairs q L m).2 (iterPairs q L m).1
      (a+m) (b+overflows q L m-m) (P196.Agent3.iterPhase m s)
      (iterPairs_admissible q L m ha) (by omega) (by omega) (ih hp) hn'.2
    have he : b+overflows q L m-m-1+clockAt q L m=
        b+(overflows q L m+clockAt q L m)-(m+1) := by omega
    have hlo : a+m+1=a+(m+1) := by omega
    rw [iterPhase_succ_right,phase_eq_F _ hn'.2]
    change Band (nextColumns (iterPairs q L m).2 (iterPairs q L m).1)
      (a+m+1) (b+overflows q L m-m-1+clockAt q L m) _ at hh
    rw [he,hlo] at hh
    exact hh

theorem protected_core_length (q : Nat → Nat) (L a b m : Nat) (ha : Admissible L q)
    (hab : a≤b) (hsize : a+2*m≤b+overflows q L m) :
    (b+overflows q L m-m)-(a+m)=(b-a)+overflows q L m-2*m := by
  have hk := overflows_le q L m ha
  omega

/-- Literal canonical digits at every stage accompany the sharp interval. -/
theorem ordinary_protected_core (n : Nat) (d q : Nat → Nat) (L a b s m : Nat)
    (hcan : Canonical n d L) (hrep : ∀ i, i<L → columnSum d L i=q i)
    (hab : a<b) (hb : b≤L) (hr : Band q a b s) (hn : s≠9)
    (hsize : a+2*m<b+overflows q L m) :
    ∃ e, Canonical (Lychrel196.orbit n m) e (L+overflows q L m) ∧
      Band (columnSum e (L+overflows q L m)) (a+m) (b+overflows q L m-m)
        (P196.Agent3.iterPhase m s) := by
  have ha := NormalizationBridge.admissible_congr L (columnSum d L) q
    (NormalizationBridge.canonical_admissible n d L hcan) hrep
  obtain ⟨e,hc,he⟩ := iterPairs_representation n d q L m hcan hrep
  have hw := iter_width q L m ha
  have hp := protected_core q L a b s m ha hab hb hr hn hsize
  rw [hw] at hc he
  refine ⟨e,hc,?_⟩
  intro i hi hj
  rw [he i (by omega)]
  exact hp i hi hj

#print axioms PaperBandBudgets.protected_step
#print axioms PaperBandBudgets.protected_core
#print axioms PaperBandBudgets.protected_core_length
#print axioms PaperBandBudgets.iter_width
#print axioms PaperBandBudgets.ordinary_protected_core

end PaperBandBudgets
