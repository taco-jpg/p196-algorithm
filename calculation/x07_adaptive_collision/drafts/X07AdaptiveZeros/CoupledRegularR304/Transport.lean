import P196.X07AdaptiveZeros.CoupledRegularR304.Data
import P196.X07AdaptiveZeros.NumericCarryCuts
import P196.X07AdaptiveZeros.Application
import P196.Agent104P620Witness.PalindromeBridge

/-! Physical transport of the exact saved numerical trace. Every carry
is recovered from the same actual canonical integer and its successor.
The finite transition certificate is an explicit hypothesis here and is
discharged by the separate assembly; no carry ports are independent. -/
namespace X07AdaptiveZeros.CoupledRegularR304
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open PaperBandBudgets Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def model (t : Nat) : Nat × (Nat → Nat) :=
  iterPairs (regularColumns 304) (phaseWord 16 304).length t

theorem phase16_row_zero : val 10 (phaseWord 16 304)=(row 0).n := by
  decide +kernel

private theorem row_zero_gap : (row 0).gap=(8,304) := by decide +kernel

attribute [local irreducible] row

private theorem valid_of_steps
    (hs : ∀ t, t<490 → TraceStep (row t) (row (t+1)))
    (t : Nat) (ht : t≤490) : Valid (row t) := by
  by_cases hlt : t<490
  · exact (hs t hlt).1
  · have he : t=490 := by omega
    subst t
    exact (hs 489 (by decide)).2.1

theorem numeric_orbit
    (hs : ∀ t, t<490 → TraceStep (row t) (row (t+1)))
    (t : Nat) (ht : t≤490) :
    Lychrel196.orbit (val 10 (phaseWord 16 304)) t=(row t).n := by
  induction t with
  | zero => exact phase16_row_zero
  | succ t ih =>
      change Lychrel196.step
        (Lychrel196.orbit (val 10 (phaseWord 16 304)) t)=(row (t+1)).n
      rw [ih (by omega)]
      exact (hs t (by omega)).2.2.1

theorem model_representation
    (hs : ∀ t, t<490 → TraceStep (row t) (row (t+1)))
    (t : Nat) (ht : t≤490) :
    (model t).1=(row t).width ∧
      ∃ d, Canonical (row t).n d (row t).width ∧
        ∀ i, i<(row t).width →
          columnSum d (row t).width i=(model t).2 i := by
  let D := phaseWord 16 304
  have hc : Canonical (val 10 D) (digitAt D) D.length :=
    (Agent422DecimalCompatibility.canonical_iff _ _ _).mp
      (phase_actual_canonical 16 304 (by decide))
  have hp : ∀ i, i<D.length →
      columnSum (digitAt D) D.length i=regularColumns 304 i := by
    intro i hi
    simpa only [regularColumns,Agent422DecimalCompatibility.columnSum_eq] using
      columnSum_list D i hi
  obtain ⟨d,hd,hrep⟩ := iterPairs_representation (val 10 D) (digitAt D)
    (regularColumns 304) D.length t hc hp
  have hn := numeric_orbit hs t ht
  change Lychrel196.orbit (val 10 D) t=(row t).n at hn
  rw [hn] at hd
  change Canonical (row t).n d (model t).1 at hd
  change (∀ i, i<(model t).1 →
    columnSum d (model t).1 i=(model t).2 i) at hrep
  have hv := valid_of_steps hs t ht
  have hw := Agent101.decimalWidth_unique (row t).n (row t).width (model t).1
    ⟨hv.1,hv.2.1,hv.2.2.1⟩
    (Agent101.canonical_decimalWidth (row t).n d (model t).1 hd)
  rw [←hw] at hd hrep
  exact ⟨hw.symm,d,hd,hrep⟩

theorem model_carry
    (hs : ∀ t, t<490 → TraceStep (row t) (row (t+1)))
    (t k : Nat) (ht : t<490) (hk : k≤(row t).width) :
    carry (model t).2 k=numericCarry (row t) (row (t+1)) k := by
  obtain ⟨hw,d,hd,hrep⟩ := model_representation hs t (by omega)
  have he := carry_congr_upto (columnSum d (row t).width)
    (model t).2 (row t).width hrep k hk
  rw [←he]
  exact NumericCarryCuts.canonical_carry_cut_of_step
    (row t).n (row (t+1)).n d (row t).width k hd hk (hs t ht).2.2.1

theorem model_gap
    (hs : ∀ t, t<490 → TraceStep (row t) (row (t+1)))
    (t : Nat) (ht : t≤490) :
    regularGap 304 t=(row t).gap := by
  induction t with
  | zero => exact row_zero_gap.symm
  | succ t ih =>
      have ht' : t<490 := by omega
      have hs' := hs t ht'
      have hw := (model_representation hs t (by omega)).1
      have hg := model_carry hs t (row t).width ht' (Nat.le_refl _)
      have hl := model_carry hs t (row t).lo ht'
        (Nat.le_trans hs'.1.2.2.2.1 hs'.1.2.2.2.2)
      have hr := model_carry hs t ((row t).width-(row t).hi) ht'
        (Nat.sub_le _ _)
      change gapStep (model t).2 (model t).1 (regularGap 304 t)=
        (row (t+1)).gap
      rw [ih (by omega),hw]
      simpa only [gapStep,Row.gap,hg,hl,hr,numericGapStep] using hs'.2.2.2

theorem actual_regular_values
    (hs : ∀ t, t<490 → TraceStep (row t) (row (t+1)))
    (t : Nat) (ht : t≤490) :
    Lychrel196.orbit (val 10 (W 10 304)) (16+t)=(row t).n := by
  have hn : Lychrel196.orbit (val 10 (phaseWord 16 304)) t=
      Lychrel196.orbit (val 10 (W 10 304)) (16+t) := by
    simp only [PaperX07Predecessors.decimal_orbit_eq]
    rw [orbit_add,sixteen_step_table 304 16 (by decide) (by decide)]
  rw [←hn]
  exact numeric_orbit hs t ht

#print axioms phase16_row_zero
#print axioms numeric_orbit
#print axioms model_representation
#print axioms model_carry
#print axioms model_gap
#print axioms actual_regular_values
end X07AdaptiveZeros.CoupledRegularR304
