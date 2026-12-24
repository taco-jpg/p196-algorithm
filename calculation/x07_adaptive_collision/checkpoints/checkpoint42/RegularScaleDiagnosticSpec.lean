import P196.X07AdaptiveZeros.CoupledPhysicalScaleNecessity

/-!
Formal specification for the one-r=100 diagnostic in
regular_scale_r100_trace.json. This file DEFINES the tested claim.
It contains no proof of that finite claim and supplies no theorem.
The computed158-step transcript must not be treated as Lean acceptance.
-/
namespace X07AdaptiveZeros.RegularScaleDiagnostic
set_option autoImplicit false
open DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory PaperBandBudgets
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open CoupledPhysicalScaleNecessity

def StepBudget (K r h : Nat) : Prop :=
  let q := (iterPairs (regularColumns r) (phaseWord 16 r).length h).2
  let L := (iterPairs (regularColumns r) (phaseWord 16 r).length h).1
  let p := regularGap r h
  (3*K)*(2*gapLength p)+
      liveFrontFourBoundaryPotential (scaledClockPotential K)
        (nextColumns q L) (gapStep q L p) ≤
    (3*K)*(2*gapLength (gapStep q L p))+
      liveFrontFourBoundaryPotential (scaledClockPotential K) q p+
        ((7*K-2)+(7*K-2))*carry q L

/-- Exact proposition suggested by the finite transcript; UNPROVED. -/
def R100Claim : Prop :=
  gapLength (regularGap 100 158)=0 ∧
    (∀ h, h<158 → StepBudget 43 100 h) ∧
    ¬StepBudget 42 100 14

/-- Exact proposition suggested by the second literal transcript; UNPROVED. -/
def R1000Claim : Prop :=
  gapLength (regularGap 1000 1619)=0 ∧
    (∀ h, h<1619 → StepBudget 44 1000 h) ∧
    ¬StepBudget 43 1000 489

/-- The stronger one-point necessary-scale obligation; UNPROVED. -/
def R1000PointScaleClaim : Prop :=
  ∀ K : Nat, StepBudget K 1000 489 → 44≤K

end X07AdaptiveZeros.RegularScaleDiagnostic
