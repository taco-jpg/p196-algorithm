import P196.X07AdaptiveZeros.CoupledRegularR304.PaddingGapTransport
import P196.X07AdaptiveZeros.CoupledRegularR304.Barrier
import P196.X07AdaptiveZeros.ZeroPaddingPotential

/-! The accepted r304 point obstruction persists at every r=304+d.
All widths, columns, overflow and tracked gaps are transported from the
same actual regular orbit. The original finite potential evaluations and
scale inequality are reused; no new numerical trajectory is searched. -/
namespace X07AdaptiveZeros.CoupledRegularR304

open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open CoupledPhysicalScaleNecessity ZeroPadding

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

attribute [local irreducible] row model paddedModel regularGap

theorem padded_point_widths_and_gaps (d : Nat) :
    (paddedModel d 489).1=821+2*d ∧
    (paddedModel d 490).1=822+2*d ∧
    regularGap (304+d) 489=(256,258+d) ∧
    regularGap (304+d) 490=(257,258+d) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [(regular_model_padding d 489 (by decide)).1,
      regular_point_widths_and_gaps.1]
  · rw [(regular_model_padding d 490 (by decide)).1,
      regular_point_widths_and_gaps.2.1]
  · rw [regular_gap_padding d 489 (by decide),
      regular_point_widths_and_gaps.2.2.1]
  · rw [regular_gap_padding d 490 (by decide),
      regular_point_widths_and_gaps.2.2.2]

theorem padded_point_overflow (d : Nat) :
    carry (paddedModel d 489).2 (paddedModel d 489).1=1 := by
  have hp := regular_model_padding d 489 (by decide)
  have hw := model_padding_width 489 (by decide)
  have hz := model_padding_zeros 489 (by decide)
  have ha : Admissible (model 489).1 (model 489).2 := by
    simpa only [model] using
      iterPairs_admissible (regularColumns 304) (phaseWord 16 304).length
        489 (regular_admissible 304)
  have hc := ZeroPadding.zero_ports (model 489).2 (model 489).1 257
    ha (by decide) (by omega) hz.1 hz.2
  have he := carry_congr_upto (paddedModel d 489).2
    (symmetricPad (model 489).2 (model 489).1 257 d)
    (paddedModel d 489).1 hp.2 (paddedModel d 489).1 (Nat.le_refl _)
  rw [he,hp.1]
  exact (ZeroPadding.carry_high (model 489).2 (model 489).1 257 d
    (model 489).1 (by omega) hc.1 hc.2.1 (by omega)).trans regular_point_overflow

theorem padded_point_potential
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat) (d : Nat) :
    liveFrontFourBoundaryPotential F (paddedModel d 489).2 (regularGap (304+d) 489)=
      liveFrontFourBoundaryPotential F (model 489).2 (regularGap 304 489) ∧
    liveFrontFourBoundaryPotential F (paddedModel d 490).2 (regularGap (304+d) 490)=
      liveFrontFourBoundaryPotential F (model 490).2 (regularGap 304 490) := by
  have hs := regular_point_widths_and_gaps.1
  have ht := regular_point_widths_and_gaps.2.1
  constructor
  · rw [(padded_point_widths_and_gaps d).2.2.1,
      regular_point_widths_and_gaps.2.2.1]
    apply ZeroPaddingPotential.live_potential_shift F (model 489).2
      (paddedModel d 489).2 (model 489).1 257 256 258 d
      (by omega) (by decide) (by decide) (by decide) (by omega) (by decide)
    intro i hi
    have hp := regular_model_padding d 489 (by decide)
    exact hp.2 i (by rw [hp.1]; exact hi)
  · rw [(padded_point_widths_and_gaps d).2.2.2,
      regular_point_widths_and_gaps.2.2.2]
    apply ZeroPaddingPotential.live_potential_shift F (model 490).2
      (paddedModel d 490).2 (model 490).1 257 257 258 d
      (by omega) (by decide) (by decide) (by decide) (by omega) (by decide)
    intro i hi
    have hp := regular_model_padding d 490 (by decide)
    exact hp.2 i (by rw [hp.1]; exact hi)

theorem padded_point_scaled_potential (K d : Nat) :
    liveFrontFourBoundaryPotential (scaledClockPotential K)
      (paddedModel d 489).2 (regularGap (304+d) 489)=2*K+85 ∧
    liveFrontFourBoundaryPotential (scaledClockPotential K)
      (paddedModel d 490).2 (regularGap (304+d) 490)=8*K+168 := by
  have hp := padded_point_potential (scaledClockPotential K) d
  have hold := regular_point_scaled_potential K
  exact ⟨hp.1.trans hold.1,hp.2.trans hold.2⟩

def PaddedPointBudget (d weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Prop :=
  weight*(2*gapLength (regularGap (304+d) 489))+
    liveFrontFourBoundaryPotential F (paddedModel d 490).2 (regularGap (304+d) 490) ≤
  weight*(2*gapLength (regularGap (304+d) 490))+
    liveFrontFourBoundaryPotential F (paddedModel d 489).2 (regularGap (304+d) 489)+
      (allowance+allowance)*carry (paddedModel d 489).2 (paddedModel d 489).1

theorem point_budget_of_padded (d weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (hbudget : PaddedPointBudget d weight allowance F) :
    PointBudget weight allowance F := by
  have hp := padded_point_potential F d
  unfold PaddedPointBudget at hbudget
  unfold PointBudget
  rw [hp.1,hp.2,padded_point_overflow d] at hbudget
  rw [regular_point_overflow]
  rw [(padded_point_widths_and_gaps d).2.2.1,
    (padded_point_widths_and_gaps d).2.2.2] at hbudget
  rw [ZeroPaddingPotential.gapLength_shift 256 258 d (by decide),
    ZeroPaddingPotential.gapLength_shift 257 258 d (by decide)] at hbudget
  rw [regular_point_widths_and_gaps.2.2.1,
    regular_point_widths_and_gaps.2.2.2] at hbudget ⊢
  simp only [gapLength,Prod.fst,Prod.snd,Nat.reduceSub,Nat.mul_add,Nat.mul_one] at hbudget ⊢
  omega

theorem fixed_tables_padded_point_scale_lower_bound (K allowance d : Nat)
    (hallowance : allowance+2=7*K)
    (hbudget : PaddedPointBudget d (3*K) allowance (scaledClockPotential K)) :
    44≤K :=
  fixed_tables_actual_point_scale_lower_bound K allowance hallowance
    (point_budget_of_padded d (3*K) allowance (scaledClockPotential K) hbudget)

/-- The original actual-regular live inequality, required only above an
arbitrary finite parameter threshold. The complete actual word, width,
overflow and same tracked interval are retained. -/
def EventuallyRegularLiveBudget (threshold weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ r h, 20≤r → threshold≤r →
    (regularGap r h).1<(regularGap r h).2 →
    (regularGap r (h+1)).1<(regularGap r (h+1)).2 →
    weight*(2*gapLength (regularGap r h))+
      liveFrontFourBoundaryPotential F
        (iterPairs (regularColumns r) (phaseWord 16 r).length (h+1)).2
        (regularGap r (h+1)) ≤
    weight*(2*gapLength (regularGap r (h+1)))+
      liveFrontFourBoundaryPotential F
        (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
        (regularGap r h)+
      (allowance+allowance)*
        carry (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
          (iterPairs (regularColumns r) (phaseWord 16 r).length h).1

theorem fixed_tables_eventual_regular_scale_lower_bound
    (K allowance threshold : Nat) (hallowance : allowance+2=7*K)
    (hbudget : EventuallyRegularLiveBudget threshold
      (3*K) allowance (scaledClockPotential K)) : 44≤K := by
  have hp := padded_point_widths_and_gaps threshold
  have hcurrent : (regularGap (304+threshold) 489).1<
      (regularGap (304+threshold) 489).2 := by
    rw [hp.2.2.1]
    simp only [Prod.fst,Prod.snd]
    omega
  have hnext : (regularGap (304+threshold) 490).1<
      (regularGap (304+threshold) 490).2 := by
    rw [hp.2.2.2]
    simp only [Prod.fst,Prod.snd]
    omega
  have h := hbudget (304+threshold) 489 (by omega) (by omega) hcurrent hnext
  apply fixed_tables_padded_point_scale_lower_bound K allowance threshold hallowance
  simpa only [PaddedPointBudget,paddedModel,Nat.reduceAdd] using h

theorem fixed_scale43_eventual_budget_impossible (threshold : Nat) :
    ¬EventuallyRegularLiveBudget threshold (3*43) (7*43-2) (scaledClockPotential 43) := by
  intro h
  have hk := fixed_tables_eventual_regular_scale_lower_bound
    43 (7*43-2) threshold (by decide) h
  omega

#print axioms padded_point_widths_and_gaps
#print axioms padded_point_overflow
#print axioms padded_point_potential
#print axioms padded_point_scaled_potential
#print axioms point_budget_of_padded
#print axioms fixed_tables_padded_point_scale_lower_bound
#print axioms fixed_tables_eventual_regular_scale_lower_bound
#print axioms fixed_scale43_eventual_budget_impossible

end X07AdaptiveZeros.CoupledRegularR304
