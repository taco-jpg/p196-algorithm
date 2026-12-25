import P196.NeutralNineCap.EightBulkPeriod
import P196.NeutralNineCap.EightBulkPrefixReturn

/-! Phase-one mass coverage in the SAME complete positive304*k return.
The accepted physical forecast and lap step are reused without repeating
any normalizer or frame-table proof. Only the nine-state scalar orbit is
checked below. This module constructs no cap and proves no width bound.
-/
namespace NeutralNineCap.EightBulkPhaseOneMassCover

open NeutralNineCap.EightBulkMass NeutralNineCap.EightBulkPeriod
open NeutralNineCap.EightBulkPrefixReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingPhaseOneReturningForecast" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkMass
    `NeutralNineCap.EightBulkMass.returning_mass_forecast))

/-- The scalar mass map at phase one is the conjugate7s+4 modulo nine. -/
def phaseOneOrbit (s : Nat) : Nat → Nat
  | 0 => s%9
  | j+1 => (7*phaseOneOrbit s j+4)%9

private theorem phase_zero_offset (j : Nat) : massOffset (304*j)=6 := by
  have hm : (304*j)%304=0 := by omega
  unfold massOffset
  rw [hm]
  rfl

private theorem forecast_phase_one (x j : Nat) :
    forecast x (1+304*j)=(2*lapForecast x j+6)%9 := by
  have hn : 1+304*j=304*j+1 := by omega
  rw [hn]
  change (2*forecast x (304*j)+massOffset (304*j))%9=
    (2*lapForecast x j+6)%9
  rw [phase_zero_offset]
  rfl

private theorem orbit_lap (x j : Nat) :
    phaseOneOrbit ((2*(x%9)+6)%9) j=(2*lapForecast x j+6)%9 := by
  induction j with
  | zero =>
      simp only [phaseOneOrbit,lapForecast,Nat.mul_zero,forecast,Nat.mod_mod]
  | succ j ih =>
      change (7*phaseOneOrbit ((2*(x%9)+6)%9) j+4)%9=
        (2*lapForecast x (j+1)+6)%9
      rw [ih,lap_forecast_step]
      omega

private theorem scalar_cover :
    ∀ s : Fin 9, ∀ r : Fin 9, ∃ j : Fin 9,
      phaseOneOrbit s.val j.val=r.val := by
  intro s r
  rcases s with ⟨s, hs⟩
  rcases r with ⟨r, hr⟩
  have hs' : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 := by omega
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 := by omega
  rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨0, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨7, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨8, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨3, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨1, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨2, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨6, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨4, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨5, by decide⟩, by decide +kernel⟩
  · rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨2, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨0, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨1, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨5, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨3, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨4, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨8, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨6, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨7, by decide⟩, by decide +kernel⟩
  · rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨1, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨8, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨0, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨4, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨2, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨3, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨7, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨5, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨6, by decide⟩, by decide +kernel⟩
  · rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨6, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨4, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨5, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨0, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨7, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨8, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨3, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨1, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨2, by decide⟩, by decide +kernel⟩
  · rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨8, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨6, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨7, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨2, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨0, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨1, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨5, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨3, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨4, by decide⟩, by decide +kernel⟩
  · rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨7, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨5, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨6, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨1, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨8, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨0, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨4, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨2, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨3, by decide⟩, by decide +kernel⟩
  · rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨3, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨1, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨2, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨6, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨4, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨5, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨0, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨7, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨8, by decide⟩, by decide +kernel⟩
  · rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨5, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨3, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨4, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨8, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨6, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨7, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨2, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨0, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨1, by decide⟩, by decide +kernel⟩
  · rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨⟨4, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨2, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨3, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨7, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨5, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨6, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨1, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨8, by decide⟩, by decide +kernel⟩
    · exact ⟨⟨0, by decide⟩, by decide +kernel⟩

/-- At each of the first nine phase-one rows, the mass equals the scalar
orbit from the actual initial mass. The period bound is inherited from
the original physical return, including its closing edge. -/
theorem phase_one_mass_at_lap (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R)
    (j : Nat) (hj : j<9) :
    (periodicRow (304*k) R (1+304*j)).sum%9=
      phaseOneOrbit ((2*((R 0).sum%9)+6)%9) j := by
  have hmin := returning_right_caps_minimum_period k R hk h
  have hbound : 1+304*j≤304*k := by omega
  have hm := existingPhaseOneReturningForecast
    (304*k) R h (1+304*j) hbound
  change (periodicRow (304*k) R (1+304*j)).sum%9=
    forecast (R 0).sum (1+304*j) at hm
  exact hm.trans ((forecast_phase_one (R 0).sum j).trans
    (orbit_lap (R 0).sum j).symm)

/-- Every mass residue modulo nine occurs among the first nine phase-one
rows of the SAME complete physical return. No response-list injectivity,
shorter return, independent cap row or finite physical census is used. -/
theorem phase_one_mass_covers_mod9 (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R) (r : Fin 9) :
    ∃ j : Fin 9, (periodicRow (304*k) R (1+304*j.val)).sum%9=r.val := by
  let s : Fin 9 := ⟨(2*((R 0).sum%9)+6)%9,Nat.mod_lt _ (by decide)⟩
  obtain ⟨j,hj⟩ := scalar_cover s r
  refine ⟨j,?_⟩
  exact (phase_one_mass_at_lap k R hk h j.val j.isLt).trans hj

#print axioms phase_one_mass_at_lap
#print axioms phase_one_mass_covers_mod9

end NeutralNineCap.EightBulkPhaseOneMassCover
