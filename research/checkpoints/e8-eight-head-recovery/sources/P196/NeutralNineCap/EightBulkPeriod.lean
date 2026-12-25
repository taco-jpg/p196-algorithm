import P196.NeutralNineCap.EightBulkMass
import Lean.PrivateName

/-! A necessary temporal divisibility condition for the same actual
eight-cell right caps. The already checked304-block mass map is reused,
and its residue clock is fed into the existing closed-J counting theorem.
There is no new normalizer table and no returned-cap construction.
-/
namespace NeutralNineCap.EightBulkPeriod

open NeutralNineCap.EightBulkMass

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/- These are direct references to the exact checked private helper proofs
in EightBulkMass, not copies of their inductive arguments. The imported
source and object remain unchanged; Lean checks both referenced types. -/
macro "existingEightMassAppend304" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkMass
    `NeutralNineCap.EightBulkMass.forecast_append304))

macro "existingEightMassClosedForecast" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkMass
    `NeutralNineCap.EightBulkMass.closed_mass_forecast))

/-- Mass observed at complete304-step physical clock boundaries. -/
def lapForecast (x k : Nat) : Nat := forecast x (304*k)

private theorem lap_first (x k : Nat) :
    lapForecast x (k+1)=lapForecast ((7*x+2)%9) k := by
  have hm : 304*(k+1)=304+304*k := by omega
  change forecast x (304*(k+1))=forecast ((7*x+2)%9) (304*k)
  rw [hm]
  simpa only [mass_monodromy304] using existingEightMassAppend304 x (304*k)

/-- Each full physical clock advances the same checked affine mass map. -/
theorem lap_forecast_step (x k : Nat) :
    lapForecast x (k+1)=(7*lapForecast x k+2)%9 := by
  induction k generalizing x with
  | zero =>
      have h := mass_monodromy304 x
      change forecast x 304=(7*(x%9)+2)%9
      omega
  | succ k ih =>
      rw [lap_first x (k+1),ih ((7*x+2)%9),← lap_first x k]

/-- A polynomial residue label for the nine-state mass clock. -/
def lapCharge (s : Nat) : Int :=
  ((3*(s%9)*(s%9)+7*(s%9))%9:Nat)

private theorem lap_charge_step_data : ∀ s : Fin 9,
    lapCharge ((7*s.val+2)%9)=(lapCharge s.val-1)%9 := by
  decide +kernel

/-- The existing affine mass map decrements this label by exactly one.
Only nine scalar residue cases are checked; no word or frame is evaluated. -/
theorem lap_charge_step (s : Nat) :
    lapCharge ((7*s+2)%9)=(lapCharge s-1)%9 := by
  have h := lap_charge_step_data ⟨s%9,Nat.mod_lt _ (by decide)⟩
  change lapCharge ((7*(s%9)+2)%9)=(lapCharge (s%9)-1)%9 at h
  have hm : (7*(s%9)+2)%9=(7*s+2)%9 := by omega
  rw [hm] at h
  simpa only [lapCharge,Nat.mod_mod] using h

private theorem count_ones (k : Nat) :
    Agent2Exterior.prefixCount (fun _ => 1) k=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Agent2Exterior.prefixCount,ih]

/-- Any complete actual right-cap return at304*k steps has nine dividing
the number of bulk-clock laps. The same original physical frames, all
independent cap rows and the final edge are inherited from EightBulkMass.
No constant-width or nonempty-tail hypothesis is added. -/
theorem returning_right_caps_laps_divisible9 (k : Nat) (R : Nat → List Nat)
    (h : ReturningRightCaps (304*k) R) : 9∣k := by
  let x := (R 0).sum
  let j : Nat → Int := fun i => lapCharge (lapForecast x i)
  have hs : ∀ i, i<k → j (i+1)=(j i-((fun _ : Nat => 1) i:Int))%9 := by
    intro i _
    change lapCharge (lapForecast x (i+1))=(lapCharge (lapForecast x i)-1)%9
    rw [lap_forecast_step]
    exact lap_charge_step _
  have hc : j k=j 0 := by
    have hm := existingEightMassClosedForecast (304*k) R h
    change lapCharge (forecast x (304*k))=lapCharge (x%9)
    exact congrArg lapCharge hm
  have hn := Agent2Exterior.closed_J_count_mod9 j (fun _ => 1) k hs hc
  rw [count_ones] at hn
  exact Nat.dvd_of_mod_eq_zero hn

/-- The actual returned seam period is therefore a multiple of2736. -/
theorem returning_right_caps_period_divisible2736 (k : Nat) (R : Nat → List Nat)
    (h : ReturningRightCaps (304*k) R) : 2736∣304*k := by
  obtain ⟨q,hq⟩ := returning_right_caps_laps_divisible9 k R h
  refine ⟨q,?_⟩
  omega

/-- The first positive period not excluded by this necessary condition is
2736 steps. The statement does not assert that any cap exists there. -/
theorem returning_right_caps_minimum_period (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCaps (304*k) R) : 2736≤304*k := by
  have hd := returning_right_caps_laps_divisible9 k R h
  have h9 := Nat.le_of_dvd hk hd
  omega

private theorem lap_forecast_three (x k : Nat) :
    lapForecast x (k+3)=(lapForecast x k+6)%9 := by
  have h0 := lap_forecast_step x k
  have h1 := lap_forecast_step x (k+1)
  have h2 := lap_forecast_step x (k+2)
  change lapForecast x (k+2)=(7*lapForecast x (k+1)+2)%9 at h1
  change lapForecast x (k+3)=(7*lapForecast x (k+2)+2)%9 at h2
  omega

/-- The residue forecast itself returns at2736 steps for every initial
mass. This certifies the limit of the mass obstruction, not a word witness. -/
theorem mass_monodromy2736 (x : Nat) : forecast x 2736=x%9 := by
  have h0 := lap_forecast_three x 0
  have h1 := lap_forecast_three x 3
  have h2 := lap_forecast_three x 6
  change lapForecast x 3=(lapForecast x 0+6)%9 at h0
  change lapForecast x 6=(lapForecast x 3+6)%9 at h1
  change lapForecast x 9=(lapForecast x 6+6)%9 at h2
  have hz : lapForecast x 0=x%9 := rfl
  change lapForecast x 9=x%9
  omega

#print axioms lap_forecast_step
#print axioms lap_charge_step
#print axioms returning_right_caps_laps_divisible9
#print axioms returning_right_caps_period_divisible2736
#print axioms returning_right_caps_minimum_period
#print axioms mass_monodromy2736

end NeutralNineCap.EightBulkPeriod
