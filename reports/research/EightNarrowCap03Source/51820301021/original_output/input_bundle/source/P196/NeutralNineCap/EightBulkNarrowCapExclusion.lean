import P196.NeutralNineCap.EightBulkEvenCharge
import P196.NeutralNineCap.EightBulkPeriod

/-! A minimum-width obstruction using only accepted E8 sources.
Three phase-one cap masses have pairwise different residues modulo three.
A cap of width at most one has mass at most eighteen and alternating sum
equal to its mass. The accepted phase-one charge is fixed modulo eleven,
which permits at most two such masses. No pending LapHead, local-stencil,
TailCarry, finite graph census, or shorter-period hypothesis is used.
-/
namespace NeutralNineCap.EightBulkNarrowCapExclusion

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open Agent2Exterior
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkMass NeutralNineCap.EightBulkPeriod
open NeutralNineCap.EightBulkEvenCharge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingNarrowMassForecast02" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkMass
    `NeutralNineCap.EightBulkMass.returning_mass_forecast))

private theorem short_row_facts (A : List Nat) (hlen : A.length≤1)
    (hbound : ∀ a, a∈A → a≤18) :
    A.sum≤18 ∧ alternatingSum A=(A.sum:Int) := by
  cases A with
  | nil =>
    constructor
    · change (0:Nat)≤18
      omega
    · rfl
  | cons a A =>
    have ht : A.length=0 := by
      simp only [List.length_cons] at hlen
      omega
    have he : A=[] := List.length_eq_zero_iff.mp ht
    subst A
    have ha : a≤18 := hbound a (by simp)
    change a≤18 ∧ (a:Int)-0=(a:Int)
    exact ⟨ha,Int.sub_zero _⟩

private theorem short_cap_facts (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R)
    (hshort : (R 0).length≤1) (t : Nat) :
    (periodicRow (304*k) R t).sum≤18 ∧
    alternatingSum (periodicRow (304*k) R t)=
      ((periodicRow (304*k) R t).sum:Int) := by
  have hw := existingChargeWidth k R hk h t
  have hl : (periodicRow (304*k) R t).length≤1 := by omega
  apply short_row_facts _ hl
  intro a ha
  have he := existingChargeEdge k R hk h t
  have hb := he.1 a (List.mem_append_right (word t) ha)
  omega

private theorem phase_one_forecast (x j : Nat) :
    forecast x (304*j+1)=(2*lapForecast x j+6)%9 := by
  have hm : (304*j)%304=0 := by omega
  have ho : massOffset (304*j)=6 := by
    simpa only [massOffset,hm,Nat.zero_mod] using
      (show massOffset 0=6 from rfl)
  change (2*forecast x (304*j)+massOffset (304*j))%9=
    (2*forecast x (304*j)+6)%9
  rw [ho]

private theorem first_three_phase_one_masses (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R) :
    (periodicRow (304*k) R 1).sum%3 ≠
      (periodicRow (304*k) R 305).sum%3 ∧
    (periodicRow (304*k) R 1).sum%3 ≠
      (periodicRow (304*k) R 609).sum%3 ∧
    (periodicRow (304*k) R 305).sum%3 ≠
      (periodicRow (304*k) R 609).sum%3 := by
  have hp := returning_right_caps_minimum_period k R hk h
  let x := (R 0).sum
  have hf0 := existingNarrowMassForecast02 (304*k) R h 1 (by omega)
  have hf1 := existingNarrowMassForecast02 (304*k) R h 305 (by omega)
  have hf2 := existingNarrowMassForecast02 (304*k) R h 609 (by omega)
  change (periodicRow (304*k) R 1).sum%9=forecast x 1 at hf0
  change (periodicRow (304*k) R 305).sum%9=forecast x 305 at hf1
  change (periodicRow (304*k) R 609).sum%9=forecast x 609 at hf2
  have hs0 := lap_forecast_step x 0
  have hs1 := lap_forecast_step x 1
  change lapForecast x 1=(7*lapForecast x 0+2)%9 at hs0
  change lapForecast x 2=(7*lapForecast x 1+2)%9 at hs1
  have ht0 := phase_one_forecast x 0
  have ht1 := phase_one_forecast x 1
  have ht2 := phase_one_forecast x 2
  change forecast x 1=(2*lapForecast x 0+6)%9 at ht0
  change forecast x 305=(2*lapForecast x 1+6)%9 at ht1
  change forecast x 609=(2*lapForecast x 2+6)%9 at ht2
  constructor
  · omega
  · constructor <;> omega

private theorem no_three_short_charges (a b c : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18)
    (hab : (a:Int)%11=(b:Int)%11)
    (hac : (a:Int)%11=(c:Int)%11)
    (hab3 : a%3 ≠ b%3) (hac3 : a%3 ≠ c%3) (hbc3 : b%3 ≠ c%3) :
    False := by
  have habne : a≠b := by
    intro he
    exact hab3 (congrArg (fun n : Nat => n%3) he)
  have hacne : a≠c := by
    intro he
    exact hac3 (congrArg (fun n : Nat => n%3) he)
  have hbcne : b≠c := by
    intro he
    exact hbc3 (congrArg (fun n : Nat => n%3) he)
  have hgap (x y : Nat) (hxy : (x:Int)%11=(y:Int)%11)
      (hne : x≠y) : x+11≤y ∨ y+11≤x := by
    by_cases hlt : x<y
    · left
      omega
    · right
      have hgt : y<x := by omega
      omega
  have habgap := hgap a b hab habne
  have hacgap := hgap a c hac hacne
  have hbcgap := hgap b c (hab.symm.trans hac) hbcne
  rcases habgap with habgap | habgap <;>
    rcases hacgap with hacgap | hacgap <;>
    rcases hbcgap with hbcgap | hbcgap <;>
    omega

/-- Every SAME complete positive304*k actual right-cap return has at
least two cap coefficients. All original physical edges, including the
closing edge and actual exterior, are retained. Only accepted imports
are required; there is no assumption of a shorter physical period. -/
theorem returning_right_caps_width_at_least_two
    (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R) :
    2≤(R 0).length := by
  by_cases hwide : 2≤(R 0).length
  · exact hwide
  · have hshort : (R 0).length≤1 := by omega
    have hA := short_cap_facts k R hk h hshort 1
    have hB := short_cap_facts k R hk h hshort 305
    have hC := short_cap_facts k R hk h hshort 609
    have hab := phase_one_lap_charge k R hk h 1
    have hac := phase_one_lap_charge k R hk h 2
    change alternatingSum (periodicRow (304*k) R 1)%11=
      alternatingSum (periodicRow (304*k) R 305)%11 at hab
    change alternatingSum (periodicRow (304*k) R 1)%11=
      alternatingSum (periodicRow (304*k) R 609)%11 at hac
    rw [hA.2,hB.2] at hab
    rw [hA.2,hC.2] at hac
    obtain ⟨hab3,hac3,hbc3⟩ := first_three_phase_one_masses k R hk h
    exact False.elim (no_three_short_charges _ _ _ hA.1 hB.1 hC.1
      hab hac hab3 hac3 hbc3)

#print axioms returning_right_caps_width_at_least_two

end NeutralNineCap.EightBulkNarrowCapExclusion
