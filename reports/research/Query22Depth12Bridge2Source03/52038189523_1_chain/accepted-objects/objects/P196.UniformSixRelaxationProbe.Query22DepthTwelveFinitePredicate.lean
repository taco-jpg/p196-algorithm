import P196.UniformSixRelaxationProbe.Query22DepthElevenFiniteBridge

/-! Exact finite coding of the same-thirty-six-row depth-twelve predicate.
There are 1470 source coordinates and twelve terminal coefficients.
The unique scalar footprint has 1470 bounds, twelve naturality records,
385 low laws, 420 high laws, 420 updates and 213 existing observations.
Values and Inlets are reused literally, including their overlapping
conjunctions. This source has no solver, periodicity or physical premise. -/
namespace UniformSixRelaxationProbe.Query22DepthTwelveFinitePredicate
open Query22DepthElevenFiniteBridge (Pointwise)
open Query22ThirdObservedLapTenthRules (Values Inlets)
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

abbrev Assignment := Fin 1482 → Nat

private def raw (x : Assignment) (n : Nat) : Nat :=
  if hn : n < 1482 then x ⟨n,hn⟩ else 0

def A (x : Assignment) (i d : Nat) : Nat :=
  if i < 35 ∧ d < 14 then raw x (3*(14*i+d))
  else if i = 35 ∧ 1 ≤ d ∧ d ≤ 12 then raw x (1469+d)
  else 0

def L (x : Assignment) (i d : Nat) : Nat :=
  if i < 35 ∧ d < 14 then raw x (3*(14*i+d)+1) else 0

def H (x : Assignment) (i d : Nat) : Nat :=
  if i < 35 ∧ d < 14 then raw x (3*(14*i+d)+2) else 0

def FiniteBounds (x : Assignment) : Prop :=
  ∀ i : Fin 35, ∀ d : Fin 14,
    A x i.val d.val ≤ 18 ∧ L x i.val d.val ≤ 1 ∧ H x i.val d.val ≤ 1

def TerminalNaturals (x : Assignment) : Prop :=
  ∀ d : Fin 12, 0 ≤ A x 35 (d.val+1)

def LowChecks (x : Assignment) : Prop :=
  ∀ i : Fin 35, ∀ d : Fin 11,
    L x i.val (d.val+1) =
      (A x i.val (d.val+1+1)+L x i.val (d.val+1+1))/10

def HighChecks (x : Assignment) : Prop :=
  ∀ i : Fin 35, ∀ d : Fin 12,
    H x i.val (d.val+1) = (A x i.val (d.val+1)+H x i.val d.val)/10

def UpdateChecks (x : Assignment) : Prop :=
  ∀ i : Fin 35, ∀ d : Fin 12,
    if i.val%2=0 then
      A x (i.val+1) (d.val+1) =
        (A x i.val (d.val+1)+L x i.val (d.val+1))%10 +
        (A x i.val (d.val+1+1)+H x i.val (d.val+1))%10
    else
      A x (i.val+1) (d.val+1) =
        (A x i.val (d.val+1)+L x i.val (d.val+1))%10 +
        (A x i.val (d.val+1)+H x i.val d.val)%10

/-- Finite quantifiers, the twelve explicit naturality records, and the
exact existing observations. No new selected carry or model is inserted. -/
def Checks (x : Assignment) : Prop :=
  FiniteBounds x ∧ TerminalNaturals x ∧ LowChecks x ∧ HighChecks x ∧
    UpdateChecks x ∧ Values (A x) ∧ Inlets (L x)

/-- Keep each finite decision behind a reusable computable function. The
generic quantifier uses the pinned core implementation without synthesizing
one decision term for the entire finite predicate and both observed windows. -/
private def finiteDecision {n : Nat} (p : Fin n → Prop)
    (decision : ∀ i, Decidable (p i)) : Decidable (∀ i, p i) :=
  @Nat.decidableForallFin n p decision

private def finiteBoundsDecision (x : Assignment) : Decidable (FiniteBounds x) := by
  unfold FiniteBounds
  refine finiteDecision _ (fun i => finiteDecision _ (fun d => ?_))
  infer_instance

private def terminalNaturalsDecision (x : Assignment) :
    Decidable (TerminalNaturals x) :=
  isTrue (fun _ => Nat.zero_le _)

private def lowChecksDecision (x : Assignment) : Decidable (LowChecks x) := by
  unfold LowChecks
  refine finiteDecision _ (fun i => finiteDecision _ (fun d => ?_))
  infer_instance

private def highChecksDecision (x : Assignment) : Decidable (HighChecks x) := by
  unfold HighChecks
  refine finiteDecision _ (fun i => finiteDecision _ (fun d => ?_))
  infer_instance

private def updateChecksDecision (x : Assignment) : Decidable (UpdateChecks x) := by
  unfold UpdateChecks
  refine finiteDecision _ (fun i => finiteDecision _ (fun d => ?_))
  infer_instance

set_option synthInstance.maxSize 2048 in
private def twoLapValuesDecision (a : Nat → Nat → Nat) :
    Decidable (Query22TwoLapFiniteModel.Values a) := by
  unfold Query22TwoLapFiniteModel.Values
  infer_instance

set_option synthInstance.maxSize 2048 in
private def twoLapInletsDecision (l : Nat → Nat → Nat) :
    Decidable (Query22TwoLapFiniteModel.Inlets l) := by
  unfold Query22TwoLapFiniteModel.Inlets
  infer_instance

private def valuesDecision (a : Nat → Nat → Nat) : Decidable (Values a) := by
  letI : Decidable (Query22TwoLapFiniteModel.Values a) :=
    twoLapValuesDecision a
  letI : Decidable (Query22TwoLapFiniteModel.Values (fun i d => a (i+12) d)) :=
    twoLapValuesDecision (fun i d => a (i+12) d)
  unfold Query22ThirdObservedLapTenthRules.Values
    Query22ThirdObservedLapNinthRules.Values
  infer_instance

private def inletsDecision (l : Nat → Nat → Nat) : Decidable (Inlets l) := by
  letI : Decidable (Query22TwoLapFiniteModel.Inlets l) :=
    twoLapInletsDecision l
  letI : Decidable (Query22TwoLapFiniteModel.Inlets (fun i d => l (i+12) d)) :=
    twoLapInletsDecision (fun i d => l (i+12) d)
  unfold Query22ThirdObservedLapTenthRules.Inlets
    Query22ThirdObservedLapNinthRules.Inlets
  infer_instance

set_option synthInstance.maxSize 2048 in
instance (x : Assignment) : Decidable (Checks x) := by
  letI : Decidable (FiniteBounds x) := finiteBoundsDecision x
  letI : Decidable (TerminalNaturals x) := terminalNaturalsDecision x
  letI : Decidable (LowChecks x) := lowChecksDecision x
  letI : Decidable (HighChecks x) := highChecksDecision x
  letI : Decidable (UpdateChecks x) := updateChecksDecision x
  letI : Decidable (Values (A x)) := valuesDecision (A x)
  letI : Decidable (Inlets (L x)) := inletsDecision (L x)
  unfold Checks
  infer_instance

/-- All-depth source bounds come from the finite cells below fourteen
and the specified zero extension at every remaining source depth. -/
theorem checks_to_pointwise {x : Assignment} (checked : Checks x) :
    Pointwise (A x) (L x) (H x) 34 12 := by
  rcases checked with ⟨bounds,_naturals,low,high,update,_values,_inlets⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi d
    by_cases hd : d < 14
    · exact bounds ⟨i,by omega⟩ ⟨d,hd⟩
    · have outside : ¬(i < 35 ∧ d < 14) := by omega
      have nonterminal : ¬(i = 35 ∧ 1 ≤ d ∧ d ≤ 12) := by omega
      simp only [A,L,H,if_neg outside,if_neg nonterminal]
      exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
  · intro i hi d positive upper
    have equation := low ⟨i,by omega⟩ ⟨d-1,by omega⟩
    have index : d-1+1=d := by omega
    simpa only [index] using equation
  · intro i hi d positive upper
    have equation := high ⟨i,by omega⟩ ⟨d-1,by omega⟩
    have index : d-1+1=d := by omega
    simpa only [index] using equation
  · intro i hi parity d positive upper
    have equation := update ⟨i,by omega⟩ ⟨d-1,by omega⟩
    have index : d-1+1=d := by omega
    simpa only [if_pos parity,index] using equation
  · intro i hi parity d positive upper
    have equation := update ⟨i,by omega⟩ ⟨d-1,by omega⟩
    have not_even : i%2≠0 := by omega
    have index : d-1+1=d := by omega
    simpa only [if_neg not_even,index] using equation

/-- The reverse direction uses exactly these interpreted arrays. Every
finite odd update has row below thirty-four, since row thirty-four is even. -/
theorem pointwise_to_checks {x : Assignment}
    (pointwise : Pointwise (A x) (L x) (H x) 34 12)
    (values : Values (A x)) (inlets : Inlets (L x)) : Checks x := by
  refine ⟨?_,?_,?_,?_,?_,values,inlets⟩
  · intro i d
    exact pointwise.bounds i.val (by have row := i.isLt; omega) d.val
  · intro d
    exact Nat.zero_le _
  · intro i d
    exact pointwise.low i.val (by have row := i.isLt; omega) (d.val+1)
      (by omega) (by have depth := d.isLt; omega)
  · intro i d
    have equation := pointwise.high i.val (by have row := i.isLt; omega) (d.val+1)
      (by omega) (by have depth := d.isLt; omega)
    have index : d.val+1-1=d.val := by omega
    simpa only [index] using equation
  · intro i d
    by_cases even : i.val%2=0
    · rw [if_pos even]
      exact pointwise.even i.val (by have row := i.isLt; omega) even (d.val+1)
        (by omega) (by have depth := d.isLt; omega)
    · rw [if_neg even]
      have odd : i.val%2=1 := by omega
      have row : i.val<34 := by have bound := i.isLt; omega
      have equation := pointwise.odd i.val row odd (d.val+1)
        (by omega) (by have depth := d.isLt; omega)
      have index : d.val+1-1=d.val := by omega
      simpa only [index] using equation

def Problem (x : Assignment) : Prop :=
  Pointwise (A x) (L x) (H x) 34 12 ∧ Values (A x) ∧ Inlets (L x)

theorem checks_iff_problem (x : Assignment) : Checks x ↔ Problem x := by
  constructor
  · intro checked
    exact ⟨checks_to_pointwise checked,checked.2.2.2.2.2.1,checked.2.2.2.2.2.2⟩
  · intro problem
    exact pointwise_to_checks problem.1 problem.2.1 problem.2.2

private theorem restrict_depth {a l h : Nat → Nat → Nat} {depth : Nat}
    (r : Pointwise a l h 34 12) (width : depth≤12) :
    Pointwise a l h 34 depth := by
  refine ⟨r.bounds,?_,?_,?_,?_⟩
  · intro i hi d positive upper
    exact r.low i hi d positive (by omega)
  · intro i hi d positive upper
    exact r.high i hi d positive (by omega)
  · intro i hi parity d positive upper
    exact r.even i hi parity d positive (by omega)
  · intro i hi parity d positive upper
    exact r.odd i hi parity d positive (by omega)

/-- Reuse the established nesting adapters after a proof-only restriction
of the available depth. Values and Inlets remain the same exact predicates. -/
theorem checked_to_observed_rules {x : Assignment} (checked : Checks x) :
    Query22ThirdObservedLapTenthRules.Rules (A x) (L x) (H x) ∧
      Query22ShiftedTenthBoundary.Boundary (A x) (L x) (H x) ∧
      Values (A x) ∧ Inlets (L x) := by
  have pointwise := checks_to_pointwise checked
  have tenth : Pointwise (A x) (L x) (H x) 34 10 :=
    restrict_depth pointwise (by decide)
  have eleventh : Pointwise (A x) (L x) (H x) 34 11 :=
    restrict_depth pointwise (by decide)
  exact ⟨Query22DepthElevenFiniteBridge.pointwise_tenth_rules tenth,
    Query22DepthElevenFiniteBridge.pointwise_eleventh_boundary eleventh,
    checked.2.2.2.2.2.1,checked.2.2.2.2.2.2⟩

/-- The terminal variables are only constrained to be natural in Checks.
Their upper bound is a consequence of the even row-thirty-four updates. -/
theorem terminal_coefficient_bound {x : Assignment} (checked : Checks x)
    (d : Nat) (positive : 1≤d) (upper : d≤12) : A x 35 d≤18 := by
  have pointwise := checks_to_pointwise checked
  have equation : A x 35 d =
      (A x 34 d+L x 34 d)%10+(A x 34 (d+1)+H x 34 d)%10 :=
    pointwise.even 34 (by decide) (by decide) d positive upper
  have first : (A x 34 d+L x 34 d)%10<10 := Nat.mod_lt _ (by decide)
  have second : (A x 34 (d+1)+H x 34 d)%10<10 := Nat.mod_lt _ (by decide)
  omega

#print axioms UniformSixRelaxationProbe.Query22DepthTwelveFinitePredicate.checks_to_pointwise
#print axioms UniformSixRelaxationProbe.Query22DepthTwelveFinitePredicate.pointwise_to_checks
#print axioms UniformSixRelaxationProbe.Query22DepthTwelveFinitePredicate.checks_iff_problem
#print axioms UniformSixRelaxationProbe.Query22DepthTwelveFinitePredicate.checked_to_observed_rules
#print axioms UniformSixRelaxationProbe.Query22DepthTwelveFinitePredicate.terminal_coefficient_bound
end UniformSixRelaxationProbe.Query22DepthTwelveFinitePredicate
