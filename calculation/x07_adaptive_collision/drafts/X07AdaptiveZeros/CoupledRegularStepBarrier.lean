import P196.X07AdaptiveZeros.CoupledPhysicalScaleNecessity
import P196.X07AdaptiveZeros.Application

/-!
One actual regular-family step requires scale at least43 for the existing
clock-adjusted coupled tables. The source is r=20 at phase16-relative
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
  18186663000000000000058545558500000000000002566927,
  91153183000000000000644100143500000000000039235108,
  171306476000000000001178200288100000000000077370227,
  893380246000000000003060203159200000000000751973398,
  1786759403000000000006011505219500000000001394056796,
  8763264334000000000065136556325500000000004443633667,
  16426627778000000000120373112641100000000008778257345,
  70801915558000000000234994249943200000000096550919806,
  131693821127000000000469988499886400000000182102830613,
  447732022408000000005158983389850400000000903231226744,
  895354154717000000009217966779701900000001707451464488,
  1779818309424100000018325944449414800000002424902918086,
  8588010403666100000102475388944652900000016673941107857,
  16175021897432200000195039887780394910000033336981216715,
  67936240860765200002144348666673454010000256816793273876,
  135773480622630400003189786333357798130000513523597537852]

private def widths : List Nat := [50,50,51,51,52,52,53,53,54,54,54,55,55,56,56,57]
private def gaps : List (Nat×Nat) := [(8,20),(8,20),(9,20),(9,20),(10,20),(10,20),(11,20),(11,20),(12,20),(12,20),(13,20),(14,20),(14,19),(15,19),(15,19),(16,19)]

def traceValue (t : Nat) : Nat := numbers.getD t 0
def traceDigit (t i : Nat) : Nat := (traceValue t / 10^i)%10
def traceWidth (t : Nat) : Nat := widths.getD t 0
def traceGap (t : Nat) : Nat×Nat := gaps.getD t (0,0)
def traceColumns (t : Nat) : Nat → Nat := columnSum (traceDigit t) (traceWidth t)

def model (t : Nat) : Nat × (Nat → Nat) :=
  iterPairs (regularColumns 20) (phaseWord 16 20).length t

private theorem quotient_value (n L : Nat) :
    DecimalDigits.value (fun i => (n/10^i)%10) L=n%10^L := by
  induction L with
  | zero => simp [DecimalDigits.value,Nat.mod_one]
  | succ L ih =>
      rw [DecimalDigits.value,ih,Nat.pow_succ,Nat.mod_mul]
      rw [Nat.mul_comm ((n/10^L)%10) (10^L)]

private theorem finite_canonical_data : ∀ t : Fin 16,
    0<traceWidth t.val ∧
    0<traceDigit t.val (traceWidth t.val-1) ∧
    traceValue t.val<10^(traceWidth t.val) := by
  decide +kernel

#print axioms quotient_value
#print axioms finite_canonical_data

private theorem trace_canonical (t : Nat) (ht : t<16) :
    DecimalDigits.Canonical (traceValue t) (traceDigit t) (traceWidth t) := by
  obtain ⟨hw,hp,hn⟩ := finite_canonical_data ⟨t,ht⟩
  refine ⟨hw,?_,hp,?_⟩
  · intro i _hi
    have hm := Nat.mod_lt (traceValue t / 10^i) (by decide : 0<10)
    change (traceValue t / 10^i)%10≤9
    omega
  · change DecimalDigits.value (fun i => (traceValue t/10^i)%10)
      (traceWidth t)=traceValue t
    rw [quotient_value,Nat.mod_eq_of_lt hn]

private theorem phase16_value : val 10 (phaseWord 16 20)=traceValue 0 := by
  decide +kernel

private theorem numeric_steps : ∀ t : Fin 15,
    Lychrel196.step (traceValue t.val)=traceValue (t.val+1) := by
  decide +kernel

#print axioms numeric_steps

private theorem numeric_orbit (t : Nat) (ht : t<16) :
    Lychrel196.orbit (val 10 (phaseWord 16 20)) t=traceValue t := by
  induction t with
  | zero => exact phase16_value
  | succ t ih =>
      change Lychrel196.step
        (Lychrel196.orbit (val 10 (phaseWord 16 20)) t)=traceValue (t+1)
      rw [ih (by omega)]
      exact numeric_steps ⟨t,by omega⟩

/-- Every retained numeral is on the SAME original regular orbit.
The theorem certifies only this16-row segment. -/
theorem actual_regular_trace (t : Nat) (ht : t≤15) :
    DecimalDigits.Canonical
      (Lychrel196.orbit (val 10 (W 10 20)) (16+t))
      (traceDigit t) (traceWidth t) := by
  have hn : Lychrel196.orbit (val 10 (phaseWord 16 20)) t=
      Lychrel196.orbit (val 10 (W 10 20)) (16+t) := by
    simp only [PaperX07Predecessors.decimal_orbit_eq]
    rw [orbit_add,sixteen_step_table 20 16 (by decide) (by decide)]
  rw [←hn,numeric_orbit t (by omega)]
  exact trace_canonical t (by omega)

private theorem model_rows (t : Nat) (ht : t<16) :
    (model t).1=traceWidth t ∧
      ∀ i, i<traceWidth t → (model t).2 i=traceColumns t i := by
  let D := phaseWord 16 20
  have hc : DecimalDigits.Canonical (val 10 D) (digitAt D) D.length :=
    (Agent422DecimalCompatibility.canonical_iff _ _ _).mp
      (phase_actual_canonical 16 20 (by decide))
  have hp : ∀ i, i<D.length →
      columnSum (digitAt D) D.length i=regularColumns 20 i := by
    intro i hi
    simpa only [regularColumns,Agent422DecimalCompatibility.columnSum_eq] using
      columnSum_list D i hi
  obtain ⟨d,hd,hrep⟩ := iterPairs_representation (val 10 D) (digitAt D)
    (regularColumns 20) D.length t hc hp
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

#print axioms finite_gap_data

private theorem model_gap (t : Nat) (ht : t<16) :
    regularGap 20 t=traceGap t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have ht' : t<16 := by omega
      have hm := model_rows t ht'
      have hg := finite_gap_data ⟨t,by omega⟩
      change gapStep (model t).2 (model t).1 (regularGap 20 t)=traceGap (t+1)
      rw [ih ht',hm.1]
      rw [gap_step_congr (model t).2 (traceColumns t)
        (traceWidth t) (traceGap t) hm.2 hg.1]
      exact hg.2

/-- Exact widths and the same tracked live gap on the regular step30→31. -/
theorem regular_point_widths_and_gaps :
    (model 14).1=56 ∧ (model 15).1=57 ∧
      regularGap 20 14=(15,19) ∧ regularGap 20 15=(16,19) := by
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
    liveFrontFourBoundaryPotential F (model 14).2 (regularGap 20 14)=
      F 12 14 4 10 12 15+F 12 14 3 1 8 9 ∧
    liveFrontFourBoundaryPotential F (model 15).2 (regularGap 20 15)=
      F 3 8 4 5 4 9+F 3 8 3 4 9 17 := by
  have h14 := (model_rows 14 (by decide)).2
  have h15 := (model_rows 15 (by decide)).2
  constructor
  · rw [regular_point_widths_and_gaps.2.2.1]
    change
      F ((model 14).2 0) ((model 14).2 1) ((model 14).2 14)
        ((model 14).2 13) ((model 14).2 12) ((model 14).2 11)+
      F ((model 14).2 0) ((model 14).2 1) ((model 14).2 19)
        ((model 14).2 20) ((model 14).2 21) ((model 14).2 22)=_
    rw [h14 0 (by decide),h14 1 (by decide),h14 14 (by decide),
      h14 13 (by decide),h14 12 (by decide),h14 11 (by decide),
      h14 19 (by decide),h14 20 (by decide),h14 21 (by decide),h14 22 (by decide)]
    rfl
  · rw [regular_point_widths_and_gaps.2.2.2]
    change
      F ((model 15).2 0) ((model 15).2 1) ((model 15).2 15)
        ((model 15).2 14) ((model 15).2 13) ((model 15).2 12)+
      F ((model 15).2 0) ((model 15).2 1) ((model 15).2 19)
        ((model 15).2 20) ((model 15).2 21) ((model 15).2 22)=_
    rw [h15 0 (by decide),h15 1 (by decide),h15 15 (by decide),
      h15 14 (by decide),h15 13 (by decide),h15 12 (by decide),
      h15 19 (by decide),h15 20 (by decide),h15 21 (by decide),h15 22 (by decide)]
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

#print axioms point_table_values

theorem regular_point_scaled_potential (K : Nat) :
    liveFrontFourBoundaryPotential (scaledClockPotential K)
      (model 14).2 (regularGap 20 14)=2 ∧
    liveFrontFourBoundaryPotential (scaledClockPotential K)
      (model 15).2 (regularGap 20 15)=4*K+170 := by
  have hp := regular_point_boundary_values (scaledClockPotential K)
  obtain ⟨h0,h1,hs,r0,r1,rr,c0,c1⟩ := point_table_values
  constructor
  · rw [hp.1]
    simp only [scaledClockPotential,clockAdjusted,h0,h1,r0,r1,c0,
      Nat.mul_zero,Nat.zero_add]
  · rw [hp.2]
    simp only [scaledClockPotential,clockAdjusted,c1,Nat.add_zero]
    calc
      (K*frontTripleWidthPotential 3 4 5 4+globalRank 3 4 5 4 8 9)+
          (K*frontTripleWidthPotential 3 3 4 9+globalRank 3 3 4 9 8 17) =
        (K*frontTripleWidthPotential 3 4 5 4+
          K*frontTripleWidthPotential 3 3 4 9)+
          (globalRank 3 4 5 4 8 9+globalRank 3 3 4 9 8 17) := by omega
      _ = K*4+170 := by rw [←Nat.mul_add,hs,rr]
      _ = 4*K+170 := by rw [Nat.mul_comm]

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
      (3*K)*(2*gapLength (regularGap 20 14))+
        liveFrontFourBoundaryPotential (scaledClockPotential K)
          (model 15).2 (regularGap 20 15) ≤
      (3*K)*(2*gapLength (regularGap 20 15))+
        liveFrontFourBoundaryPotential (scaledClockPotential K)
          (model 14).2 (regularGap 20 14)+
        (allowance+allowance)*carry (model 14).2 (model 14).1) :
    43≤K := by
  have hp := regular_point_scaled_potential K
  rw [hp.1,hp.2,regular_point_overflow,
    regular_point_widths_and_gaps.2.2.1,regular_point_widths_and_gaps.2.2.2] at hbudget
  change (3*K)*(2*4)+(4*K+170)≤(3*K)*(2*3)+2+(allowance+allowance)*1 at hbudget
  omega

attribute [local irreducible] model regularGap

/-- Even a budget required only along the genuine regular family must
retain scale at least43 for these exact H/R/clock tables. -/
theorem fixed_tables_actual_regular_scale_lower_bound (K allowance : Nat)
    (hallowance : allowance+2=7*K)
    (hbudget : ActualRegularLiveBudget (3*K) allowance (scaledClockPotential K)) :
    43≤K := by
  have hcurrent : (regularGap 20 14).1<(regularGap 20 14).2 := by
    rw [regular_point_widths_and_gaps.2.2.1]
    decide
  have hnext : (regularGap 20 15).1<(regularGap 20 15).2 := by
    rw [regular_point_widths_and_gaps.2.2.2]
    decide
  have h := hbudget 20 14 (Nat.le_refl 20) hcurrent hnext
  apply fixed_tables_actual_point_scale_lower_bound K allowance hallowance
  simpa only [model,Nat.reduceAdd] using h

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
