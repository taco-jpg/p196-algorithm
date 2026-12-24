import P196.X07AdaptiveZeros.CoupledRegularR304.TraceAssembly
import P196.X07AdaptiveZeros.CoupledRegularR304.PointData
import P196.X07AdaptiveZeros.CoupledRegularStepBarrier

/-! The saved actual regular point r304,h489 requires K>=44 for the
unchanged H/R/outer-clock tables. All 490 numerical transitions and the
same tracked gap are bound to the actual ordinary orbit. This is a
necessary scale bound, not a sufficiency claim or a P196 resolution. -/
namespace X07AdaptiveZeros.CoupledRegularR304
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open PaperBandBudgets Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open CoupledRank FrontFourClock CoupledPhysicalScaleNecessity
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000
attribute [local irreducible] row model regularGap

private theorem terminal_model_columns :
    (∀ i, i<821 → (model 489).2 i=sourceColumns i) ∧
    (∀ i, i<822 → (model 490).2 i=targetColumns i) := by
  constructor
  · obtain ⟨hw,d,hd,hrep⟩ := recorded_model_representation 489 (by decide)
    rw [terminal_rows.1] at hd hrep
    obtain ⟨heWidth,heq⟩ :=
      SevenColumnKernel.PalindromeBridge.canonical_unique source_canonical hd
    intro i hi
    have hh := hrep i hi
    simpa only [sourceColumns,columnSum,reflected,
      heq i hi,heq (821-1-i) (by omega)] using hh.symm
  · obtain ⟨hw,d,hd,hrep⟩ := recorded_model_representation 490 (by decide)
    rw [terminal_rows.2.2.1] at hd hrep
    obtain ⟨heWidth,heq⟩ :=
      SevenColumnKernel.PalindromeBridge.canonical_unique target_canonical hd
    intro i hi
    have hh := hrep i hi
    simpa only [targetColumns,columnSum,reflected,
      heq i hi,heq (822-1-i) (by omega)] using hh.symm

theorem regular_point_widths_and_gaps :
    (model 489).1=821 ∧ (model 490).1=822 ∧
      regularGap 304 489=(256,258) ∧ regularGap 304 490=(257,258) := by
  exact ⟨((recorded_model_representation 489 (by decide)).1).trans terminal_rows.1,
    ((recorded_model_representation 490 (by decide)).1).trans terminal_rows.2.2.1,
    (recorded_model_gap 489 (by decide)).trans terminal_rows.2.1,
    (recorded_model_gap 490 (by decide)).trans terminal_rows.2.2.2.1⟩

theorem regular_point_overflow : carry (model 489).2 (model 489).1=1 := by
  rw [regular_point_widths_and_gaps.1]
  have hk : 821≤(row 489).width := by
    rw [terminal_rows.1]
    exact Nat.le_refl 821
  have h := recorded_model_carry 489 821 (by decide) hk
  exact h.trans terminal_rows.2.2.2.2

theorem regular_point_boundary_values
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat) :
    liveFrontFourBoundaryPotential F (model 489).2 (regularGap 304 489)=
      F 14 18 13 9 15 12+F 14 18 5 6 2 15 ∧
    liveFrontFourBoundaryPotential F (model 490).2 (regularGap 304 490)=
      F 5 14 4 4 6 9+F 5 14 5 11 8 8 := by
  have hs := source_coordinates
  have ht := target_coordinates
  simp only [Prod.mk.injEq] at hs ht
  obtain ⟨⟨s0,s1⟩,⟨s255,s254,s253,s252⟩,⟨s258,s259,s260,s261⟩⟩ := hs
  obtain ⟨⟨t0,t1⟩,⟨t256,t255,t254,t253⟩,⟨t258,t259,t260,t261⟩⟩ := ht
  have h489 := terminal_model_columns.1
  have h490 := terminal_model_columns.2
  constructor
  · rw [regular_point_widths_and_gaps.2.2.1]
    change
      F ((model 489).2 0) ((model 489).2 1) ((model 489).2 255)
        ((model 489).2 254) ((model 489).2 253) ((model 489).2 252)+
      F ((model 489).2 0) ((model 489).2 1) ((model 489).2 258)
        ((model 489).2 259) ((model 489).2 260) ((model 489).2 261)=_
    rw [h489 0 (by decide),h489 1 (by decide),h489 255 (by decide),
      h489 254 (by decide),h489 253 (by decide),h489 252 (by decide),
      h489 258 (by decide),h489 259 (by decide),h489 260 (by decide),
      h489 261 (by decide),s0,s1,s255,s254,s253,s252,s258,s259,s260,s261]
  · rw [regular_point_widths_and_gaps.2.2.2]
    change
      F ((model 490).2 0) ((model 490).2 1) ((model 490).2 256)
        ((model 490).2 255) ((model 490).2 254) ((model 490).2 253)+
      F ((model 490).2 0) ((model 490).2 1) ((model 490).2 258)
        ((model 490).2 259) ((model 490).2 260) ((model 490).2 261)=_
    rw [h490 0 (by decide),h490 1 (by decide),h490 256 (by decide),
      h490 255 (by decide),h490 254 (by decide),h490 253 (by decide),
      h490 258 (by decide),h490 259 (by decide),h490 260 (by decide),
      h490 261 (by decide),t0,t1,t256,t255,t254,t253,t258,t259,t260,t261]

private theorem point_table_values :
    frontTripleWidthPotential 14 13 9 15+frontTripleWidthPotential 14 5 6 2=2 ∧
    frontTripleWidthPotential 5 4 4 6+frontTripleWidthPotential 5 5 11 8=8 ∧
    globalRank 14 13 9 15 18 12+globalRank 14 5 6 2 18 15=83 ∧
    globalRank 5 4 4 6 14 9+globalRank 5 5 11 8 14 8=168 ∧
    outerPotential 14=1 ∧ outerPotential 5=0 := by
  decide +kernel

theorem regular_point_scaled_potential (K : Nat) :
    liveFrontFourBoundaryPotential (scaledClockPotential K)
      (model 489).2 (regularGap 304 489)=2*K+85 ∧
    liveFrontFourBoundaryPotential (scaledClockPotential K)
      (model 490).2 (regularGap 304 490)=8*K+168 := by
  have hp := regular_point_boundary_values (scaledClockPotential K)
  obtain ⟨h0,h1,r0,r1,c0,c1⟩ := point_table_values
  constructor
  · rw [hp.1]
    simp only [scaledClockPotential,clockAdjusted,c0]
    calc
      (K*frontTripleWidthPotential 14 13 9 15+globalRank 14 13 9 15 18 12+1)+
          (K*frontTripleWidthPotential 14 5 6 2+globalRank 14 5 6 2 18 15+1) =
        K*(frontTripleWidthPotential 14 13 9 15+frontTripleWidthPotential 14 5 6 2)+
          (globalRank 14 13 9 15 18 12+globalRank 14 5 6 2 18 15)+2 := by
            rw [Nat.mul_add]
            omega
      _ = 2*K+85 := by rw [h0,r0]; omega
  · rw [hp.2]
    simp only [scaledClockPotential,clockAdjusted,c1,Nat.add_zero]
    calc
      (K*frontTripleWidthPotential 5 4 4 6+globalRank 5 4 4 6 14 9)+
          (K*frontTripleWidthPotential 5 5 11 8+globalRank 5 5 11 8 14 8) =
        K*(frontTripleWidthPotential 5 4 4 6+frontTripleWidthPotential 5 5 11 8)+
          (globalRank 5 4 4 6 14 9+globalRank 5 5 11 8 14 8) := by
            rw [Nat.mul_add]
            omega
      _ = 8*K+168 := by rw [h1,r1]; omega

def PointBudget (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Prop :=
  weight*(2*gapLength (regularGap 304 489))+
    liveFrontFourBoundaryPotential F (model 490).2 (regularGap 304 490) ≤
  weight*(2*gapLength (regularGap 304 490))+
    liveFrontFourBoundaryPotential F (model 489).2 (regularGap 304 489)+
      (allowance+allowance)*carry (model 489).2 (model 489).1

theorem fixed_tables_actual_point_scale_inequality (K allowance : Nat)
    (hallowance : allowance+2=7*K)
    (hbudget : PointBudget (3*K) allowance (scaledClockPotential K)) :
    87≤2*K := by
  have hp := regular_point_scaled_potential K
  unfold PointBudget at hbudget
  rw [hp.1,hp.2,regular_point_overflow,
    regular_point_widths_and_gaps.2.2.1,
    regular_point_widths_and_gaps.2.2.2] at hbudget
  change (3*K)*(2*2)+(8*K+168)≤
    (3*K)*(2*1)+(2*K+85)+(allowance+allowance)*1 at hbudget
  omega

theorem fixed_tables_actual_point_scale_lower_bound (K allowance : Nat)
    (hallowance : allowance+2=7*K)
    (hbudget : PointBudget (3*K) allowance (scaledClockPotential K)) :
    44≤K := by
  have h := fixed_tables_actual_point_scale_inequality K allowance hallowance hbudget
  omega

theorem fixed_tables_actual_regular_scale_lower_bound (K allowance : Nat)
    (hallowance : allowance+2=7*K)
    (hbudget : CoupledRegularStepBarrier.ActualRegularLiveBudget
      (3*K) allowance (scaledClockPotential K)) : 44≤K := by
  have hcurrent : (regularGap 304 489).1<(regularGap 304 489).2 := by
    rw [regular_point_widths_and_gaps.2.2.1]
    decide
  have hnext : (regularGap 304 490).1<(regularGap 304 490).2 := by
    rw [regular_point_widths_and_gaps.2.2.2]
    decide
  have h := hbudget 304 489 (by decide) hcurrent hnext
  apply fixed_tables_actual_point_scale_lower_bound K allowance hallowance
  simpa only [PointBudget,model,Nat.reduceAdd] using h

theorem fixed_scale43_regular_budget_impossible :
    ¬CoupledRegularStepBarrier.ActualRegularLiveBudget
      (3*43) (7*43-2) (scaledClockPotential 43) := by
  intro h
  have hk := fixed_tables_actual_regular_scale_lower_bound 43 (7*43-2) (by decide) h
  omega

#print axioms regular_point_widths_and_gaps
#print axioms regular_point_overflow
#print axioms regular_point_boundary_values
#print axioms regular_point_scaled_potential
#print axioms fixed_tables_actual_point_scale_inequality
#print axioms fixed_tables_actual_point_scale_lower_bound
#print axioms fixed_tables_actual_regular_scale_lower_bound
#print axioms fixed_scale43_regular_budget_impossible
end X07AdaptiveZeros.CoupledRegularR304
