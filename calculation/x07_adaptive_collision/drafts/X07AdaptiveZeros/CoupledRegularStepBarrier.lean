import P196.X07AdaptiveZeros.CoupledPhysicalScaleNecessity
import P196.X07AdaptiveZeros.Application

/-!
One actual regular-family step requires scale at least43 for the existing
clock-adjusted coupled tables. The source is r=100 at phase16-relative
time14, not an arbitrary realizable paired row.

The literal trace below covers only times16 through31. Ordinary integer
addition is checked directly, then canonical uniqueness and bounded carry
congruence transport its rows and tracked gap to the existing iterPairs
model. No recursive iterPairs numeral evaluation or158-step census is used.
-/
namespace X07AdaptiveZeros.CoupledRegularStepBarrier
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory
open PaperBandBudgets Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open CoupledRank FrontFourClock CoupledPhysicalScaleNecessity

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

private def numbers : List Nat := [
  181866630000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005854555850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002566927,
  911531830000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000064410014350000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000039235108,
  1713064760000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000117820028810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000077370227,
  8933802460000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000306020315920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000751973398,
  17867594030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000601150521950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001394056796,
  87632643340000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006513655632550000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004443633667,
  164266277780000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012037311264110000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008778257345,
  708019155580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023499424994320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000096550919806,
  1316938211270000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046998849988640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182102830613,
  4477320224080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000515898338985040000000000000000000000000000000000000000000000000000000000000000000000000000000000000000903231226744,
  8953541547170000000000000000000000000000000000000000000000000000000000000000000000000000000000000000921796677970190000000000000000000000000000000000000000000000000000000000000000000000000000000000000001707451464488,
  17798183094241000000000000000000000000000000000000000000000000000000000000000000000000000000000000001832594444941480000000000000000000000000000000000000000000000000000000000000000000000000000000000000002424902918086,
  85880104036661000000000000000000000000000000000000000000000000000000000000000000000000000000000000010247538894465290000000000000000000000000000000000000000000000000000000000000000000000000000000000000016673941107857,
  161750218974322000000000000000000000000000000000000000000000000000000000000000000000000000000000000019503988778039491000000000000000000000000000000000000000000000000000000000000000000000000000000000000033336981216715,
  679362408607652000000000000000000000000000000000000000000000000000000000000000000000000000000000000214434866667345401000000000000000000000000000000000000000000000000000000000000000000000000000000000000256816793273876,
  1357734806226304000000000000000000000000000000000000000000000000000000000000000000000000000000000000318978633335779813000000000000000000000000000000000000000000000000000000000000000000000000000000000000513523597537852]

private def digitWords : List (List Nat) := [
  ([7,2,9,6,6,5,2] ++ List.replicate 93 0 ++ [5,8,5,5,5,4,5,8,5] ++ List.replicate 93 0 ++ [3,6,6,6,8,1,8,1]),
  ([8,0,1,5,3,2,9,3] ++ List.replicate 92 0 ++ [5,3,4,1,0,0,1,4,4,6] ++ List.replicate 92 0 ++ [3,8,1,3,5,1,1,9]),
  ([7,2,2,0,7,3,7,7] ++ List.replicate 92 0 ++ [1,8,8,2,0,0,2,8,7,1,1] ++ List.replicate 91 0 ++ [6,7,4,6,0,3,1,7,1]),
  ([8,9,3,3,7,9,1,5,7] ++ List.replicate 91 0 ++ [2,9,5,1,3,0,2,0,6,0,3] ++ List.replicate 91 0 ++ [6,4,2,0,8,3,3,9,8]),
  ([6,9,7,6,5,0,4,9,3,1] ++ List.replicate 90 0 ++ [5,9,1,2,5,0,5,1,1,0,6] ++ List.replicate 91 0 ++ [3,0,4,9,5,7,6,8,7,1]),
  ([7,6,6,3,3,6,3,4,4,4] ++ List.replicate 90 0 ++ [5,5,2,3,6,5,5,6,3,1,5,6] ++ List.replicate 90 0 ++ [4,3,3,4,6,2,3,6,7,8]),
  ([5,4,3,7,5,2,8,7,7,8] ++ List.replicate 90 0 ++ [1,1,4,6,2,1,1,3,7,3,0,2,1] ++ List.replicate 89 0 ++ [8,7,7,7,2,6,6,2,4,6,1]),
  ([6,0,8,9,1,9,0,5,5,6,9] ++ List.replicate 89 0 ++ [2,3,4,9,9,4,2,4,9,9,4,3,2] ++ List.replicate 89 0 ++ [8,5,5,5,1,9,1,0,8,0,7]),
  ([3,1,6,0,3,8,2,0,1,2,8,1] ++ List.replicate 88 0 ++ [4,6,8,8,9,9,4,8,8,9,9,6,4] ++ List.replicate 89 0 ++ [7,2,1,1,2,8,3,9,6,1,3,1]),
  ([4,4,7,6,2,2,1,3,2,3,0,9] ++ List.replicate 88 0 ++ [4,0,5,8,9,8,3,3,8,9,8,5,1,5] ++ List.replicate 88 0 ++ [8,0,4,2,2,0,2,3,7,7,4,4]),
  ([8,8,4,4,6,4,1,5,4,7,0,7,1] ++ List.replicate 87 0 ++ [9,1,0,7,9,7,7,6,6,9,7,1,2,9] ++ List.replicate 88 0 ++ [7,1,7,4,5,1,4,5,3,5,9,8]),
  ([6,8,0,8,1,9,2,0,9,4,2,4,2] ++ List.replicate 87 0 ++ [8,4,1,4,9,4,4,4,4,9,5,2,3,8,1] ++ List.replicate 86 0 ++ [1,4,2,4,9,0,3,8,1,8,9,7,7,1]),
  ([7,5,8,7,0,1,1,4,9,3,7,6,6,1] ++ List.replicate 86 0 ++ [9,2,5,6,4,4,9,8,8,3,5,7,4,2,0,1] ++ List.replicate 85 0 ++ [1,6,6,6,3,0,4,0,1,0,8,8,5,8]),
  ([5,1,7,6,1,2,1,8,9,6,3,3,3,3] ++ List.replicate 85 0 ++ [1,9,4,9,3,0,8,7,7,8,8,9,3,0,5,9,1] ++ List.replicate 85 0 ++ [2,2,3,4,7,9,8,1,2,0,5,7,1,6,1]),
  ([6,7,8,3,7,2,3,9,7,6,1,8,6,5,2] ++ List.replicate 84 0 ++ [1,0,4,5,4,3,7,6,6,6,6,8,4,3,4,4,1,2] ++ List.replicate 84 0 ++ [2,5,6,7,0,6,8,0,4,2,6,3,9,7,6]),
  ([2,5,8,7,3,5,7,9,5,3,2,5,3,1,5] ++ List.replicate 84 0 ++ [3,1,8,9,7,7,5,3,3,3,3,6,8,7,9,8,1,3] ++ List.replicate 84 0 ++ [4,0,3,6,2,2,6,0,8,4,3,7,7,5,3,1])]

private def widths : List Nat := [210,210,211,211,212,212,213,213,214,214,214,215,215,216,216,217]
private def gaps : List (Nat×Nat) := [(8,100),(8,100),(9,100),(9,100),(10,100),(10,100),(11,100),(11,100),(12,100),(12,100),(13,100),(14,100),(14,99),(15,99),(15,99),(16,99)]

def traceValue (t : Nat) : Nat := numbers.getD t 0
def traceDigit (t i : Nat) : Nat := digitAt (digitWords.getD t []) i
def traceWidth (t : Nat) : Nat := widths.getD t 0
def traceGap (t : Nat) : Nat×Nat := gaps.getD t (0,0)
def traceColumns (t : Nat) : Nat → Nat := columnSum (traceDigit t) (traceWidth t)

def model (t : Nat) : Nat × (Nat → Nat) :=
  iterPairs (regularColumns 100) (phaseWord 16 100).length t

private theorem finite_canonical_data : ∀ t : Fin 16,
    0<traceWidth t.val ∧
    (∀ i : Fin (traceWidth t.val), traceDigit t.val i.val≤9) ∧
    0<traceDigit t.val (traceWidth t.val-1) ∧
    DecimalDigits.value (traceDigit t.val) (traceWidth t.val)=traceValue t.val := by
  decide +kernel

private theorem trace_canonical (t : Nat) (ht : t<16) :
    DecimalDigits.Canonical (traceValue t) (traceDigit t) (traceWidth t) := by
  obtain ⟨hw,hd,hp,hv⟩ := finite_canonical_data ⟨t,ht⟩
  exact ⟨hw,(fun i hi => hd ⟨i,hi⟩),hp,hv⟩

private theorem phase16_value : val 10 (phaseWord 16 100)=traceValue 0 := by
  decide +kernel

private theorem numeric_steps : ∀ t : Fin 15,
    Lychrel196.step (traceValue t.val)=traceValue (t.val+1) := by
  decide +kernel

private theorem numeric_orbit (t : Nat) (ht : t<16) :
    Lychrel196.orbit (val 10 (phaseWord 16 100)) t=traceValue t := by
  induction t with
  | zero => exact phase16_value
  | succ t ih =>
      change Lychrel196.step
        (Lychrel196.orbit (val 10 (phaseWord 16 100)) t)=traceValue (t+1)
      rw [ih (by omega)]
      exact numeric_steps ⟨t,by omega⟩

/-- Every retained numeral is on the SAME original regular orbit.
The theorem certifies only this16-row segment. -/
theorem actual_regular_trace (t : Nat) (ht : t≤15) :
    DecimalDigits.Canonical
      (Lychrel196.orbit (val 10 (W 10 100)) (16+t))
      (traceDigit t) (traceWidth t) := by
  have hn : Lychrel196.orbit (val 10 (phaseWord 16 100)) t=
      Lychrel196.orbit (val 10 (W 10 100)) (16+t) := by
    simp only [PaperX07Predecessors.decimal_orbit_eq]
    rw [orbit_add,sixteen_step_table 100 16 (by decide) (by decide)]
  rw [←hn,numeric_orbit t (by omega)]
  exact trace_canonical t (by omega)

private theorem model_rows (t : Nat) (ht : t<16) :
    (model t).1=traceWidth t ∧
      ∀ i, i<traceWidth t → (model t).2 i=traceColumns t i := by
  let D := phaseWord 16 100
  have hc : DecimalDigits.Canonical (val 10 D) (digitAt D) D.length :=
    (Agent422DecimalCompatibility.canonical_iff _ _ _).mp
      (phase_actual_canonical 16 100 (by decide))
  have hp : ∀ i, i<D.length →
      columnSum (digitAt D) D.length i=regularColumns 100 i := by
    intro i hi
    simpa only [regularColumns,Agent422DecimalCompatibility.columnSum_eq] using
      columnSum_list D i hi
  obtain ⟨d,hd,hrep⟩ := iterPairs_representation (val 10 D) (digitAt D)
    (regularColumns 100) D.length t hc hp
  have hn := numeric_orbit t ht
  change Lychrel196.orbit (val 10 D) t=traceValue t at hn
  rw [hn] at hd
  obtain ⟨hw,heq⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique (trace_canonical t ht) hd
  change traceWidth t=(model t).1 at hw
  refine ⟨hw.symm,?_⟩
  intro i hi
  have hh := hrep i (by change i<(model t).1; omega)
  change columnSum d (model t).1 i=(model t).2 i at hh
  rw [←hw] at hh
  simpa only [traceColumns,columnSum,reflected,
    heq i hi,heq (traceWidth t-1-i) (by omega)] using hh.symm

private theorem gap_step_congr (q q' : Nat → Nat) (L : Nat) (p : Nat×Nat)
    (he : ∀ i, i<L → q i=q' i) (hlo : p.1≤L) :
    gapStep q L p=gapStep q' L p := by
  have hg := carry_congr_upto q q' L he L (Nat.le_refl _)
  have hl := carry_congr_upto q q' L he p.1 hlo
  have hr := carry_congr_upto q q' L he (L-p.2) (Nat.sub_le _ _)
  simp only [gapStep,hg,hl,hr]

private theorem finite_gap_data : ∀ t : Fin 15,
    (traceGap t.val).1≤traceWidth t.val ∧
      gapStep (traceColumns t.val) (traceWidth t.val) (traceGap t.val)=
        traceGap (t.val+1) := by
  decide +kernel

private theorem model_gap (t : Nat) (ht : t<16) :
    regularGap 100 t=traceGap t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have ht' : t<16 := by omega
      have hm := model_rows t ht'
      have hg := finite_gap_data ⟨t,by omega⟩
      change gapStep (model t).2 (model t).1 (regularGap 100 t)=traceGap (t+1)
      rw [ih ht',hm.1]
      rw [gap_step_congr (model t).2 (traceColumns t)
        (traceWidth t) (traceGap t) hm.2 hg.1]
      exact hg.2

/-- Exact widths and the same tracked live gap on the regular step30→31. -/
theorem regular_point_widths_and_gaps :
    (model 14).1=216 ∧ (model 15).1=217 ∧
      regularGap 100 14=(15,99) ∧ regularGap 100 15=(16,99) := by
  exact ⟨(model_rows 14 (by decide)).1,(model_rows 15 (by decide)).1,
    model_gap 14 (by decide),model_gap 15 (by decide)⟩

theorem regular_point_overflow : carry (model 14).2 (model 14).1=1 := by
  have hm := model_rows 14 (by decide)
  rw [hm.1]
  rw [carry_congr_upto (model 14).2 (traceColumns 14) (traceWidth 14)
    hm.2 (traceWidth 14) (Nat.le_refl _)]
  decide +kernel

/-- The two physical frontier windows are evaluated from their same
complete actual rows; no independent boundary inlet is supplied. -/
theorem regular_point_boundary_values
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat) :
    liveFrontFourBoundaryPotential F (model 14).2 (regularGap 100 14)=
      F 12 14 4 10 12 15+F 12 14 3 1 8 9 ∧
    liveFrontFourBoundaryPotential F (model 15).2 (regularGap 100 15)=
      F 3 8 4 5 4 9+F 3 8 3 4 9 17 := by
  have h14 := (model_rows 14 (by decide)).2
  have h15 := (model_rows 15 (by decide)).2
  constructor
  · rw [regular_point_widths_and_gaps.2.2.1]
    change
      F ((model 14).2 0) ((model 14).2 1) ((model 14).2 14)
        ((model 14).2 13) ((model 14).2 12) ((model 14).2 11)+
      F ((model 14).2 0) ((model 14).2 1) ((model 14).2 99)
        ((model 14).2 100) ((model 14).2 101) ((model 14).2 102)=_
    rw [h14 0 (by decide),h14 1 (by decide),h14 14 (by decide),
      h14 13 (by decide),h14 12 (by decide),h14 11 (by decide),
      h14 99 (by decide),h14 100 (by decide),h14 101 (by decide),h14 102 (by decide)]
    rfl
  · rw [regular_point_widths_and_gaps.2.2.2]
    change
      F ((model 15).2 0) ((model 15).2 1) ((model 15).2 15)
        ((model 15).2 14) ((model 15).2 13) ((model 15).2 12)+
      F ((model 15).2 0) ((model 15).2 1) ((model 15).2 99)
        ((model 15).2 100) ((model 15).2 101) ((model 15).2 102)=_
    rw [h15 0 (by decide),h15 1 (by decide),h15 15 (by decide),
      h15 14 (by decide),h15 13 (by decide),h15 12 (by decide),
      h15 99 (by decide),h15 100 (by decide),h15 101 (by decide),h15 102 (by decide)]
    rfl

private theorem point_table_values :
    frontTripleWidthPotential 12 4 10 12=0 ∧
      frontTripleWidthPotential 12 3 1 8=0 ∧
      frontTripleWidthPotential 3 4 5 4+frontTripleWidthPotential 3 3 4 9=4 ∧
      globalRank 12 4 10 12 14 15=0 ∧
      globalRank 12 3 1 8 14 9=0 ∧
      globalRank 3 4 5 4 8 9+globalRank 3 3 4 9 8 17=170 ∧
      outerPotential 12=1 ∧ outerPotential 3=0 := by
  decide +kernel

theorem regular_point_scaled_potential (K : Nat) :
    liveFrontFourBoundaryPotential (scaledClockPotential K)
      (model 14).2 (regularGap 100 14)=2 ∧
    liveFrontFourBoundaryPotential (scaledClockPotential K)
      (model 15).2 (regularGap 100 15)=4*K+170 := by
  have hp := regular_point_boundary_values (scaledClockPotential K)
  obtain ⟨h0,h1,hs,r0,r1,rr,c0,c1⟩ := point_table_values
  dsimp only [scaledClockPotential,clockAdjusted] at hp
  rw [h0,h1,r0,r1,c0,c1] at hp
  have hm : K*frontTripleWidthPotential 3 4 5 4+
      K*frontTripleWidthPotential 3 3 4 9=K*4 := by
    rw [←Nat.mul_add,hs]
  constructor <;> omega

/-- The existing live inequality, restricted to ACTUAL regular orbits
and steps whose same tracked gap is live on both sides. -/
def ActualRegularLiveBudget (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ r h, 20≤r →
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

/-- Necessity at the one certified actual regular step. This is not a
claim that scale43 is sufficient anywhere else. -/
theorem fixed_tables_actual_point_scale_lower_bound (K allowance : Nat)
    (hallowance : allowance+2=7*K)
    (hbudget :
      (3*K)*(2*gapLength (regularGap 100 14))+
        liveFrontFourBoundaryPotential (scaledClockPotential K)
          (model 15).2 (regularGap 100 15) ≤
      (3*K)*(2*gapLength (regularGap 100 15))+
        liveFrontFourBoundaryPotential (scaledClockPotential K)
          (model 14).2 (regularGap 100 14)+
        (allowance+allowance)*carry (model 14).2 (model 14).1) :
    43≤K := by
  have hp := regular_point_scaled_potential K
  rw [hp.1,hp.2,regular_point_overflow,
    regular_point_widths_and_gaps.2.2.1,regular_point_widths_and_gaps.2.2.2] at hbudget
  change (3*K)*(2*84)+(4*K+170)≤(3*K)*(2*83)+2+(allowance+allowance)*1 at hbudget
  omega

/-- Even a budget required only along the genuine regular family must
retain scale at least43 for these exact H/R/clock tables. -/
theorem fixed_tables_actual_regular_scale_lower_bound (K allowance : Nat)
    (hallowance : allowance+2=7*K)
    (hbudget : ActualRegularLiveBudget (3*K) allowance (scaledClockPotential K)) :
    43≤K := by
  have h := hbudget 100 14 (by decide)
    (by rw [regular_point_widths_and_gaps.2.2.1]; decide)
    (by change (regularGap 100 15).1<(regularGap 100 15).2
        rw [regular_point_widths_and_gaps.2.2.2]; decide)
  exact fixed_tables_actual_point_scale_lower_bound K allowance hallowance h

theorem fixed_scale42_regular_budget_impossible :
    ¬ActualRegularLiveBudget (3*42) (7*42-2) (scaledClockPotential 42) := by
  intro h
  have hk := fixed_tables_actual_regular_scale_lower_bound 42 (7*42-2) (by decide) h
  omega

#print axioms actual_regular_trace
#print axioms regular_point_widths_and_gaps
#print axioms regular_point_overflow
#print axioms regular_point_boundary_values
#print axioms regular_point_scaled_potential
#print axioms fixed_tables_actual_point_scale_lower_bound
#print axioms fixed_tables_actual_regular_scale_lower_bound
#print axioms fixed_scale42_regular_budget_impossible
end X07AdaptiveZeros.CoupledRegularStepBarrier
