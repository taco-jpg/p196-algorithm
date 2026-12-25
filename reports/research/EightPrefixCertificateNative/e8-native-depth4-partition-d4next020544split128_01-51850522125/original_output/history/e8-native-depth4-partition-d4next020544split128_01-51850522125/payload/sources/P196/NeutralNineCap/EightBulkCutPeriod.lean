import P196.NeutralNineCap.EightBulkCuts
import P196.NeutralNineCap.EightBulkPeriod
import Lean.PrivateName

/-! The checked all-cut transport for complete multiples of the physical
304-step clock. The existing words, ports, physical frames and scalar mass
theorem are reused. Only the cyclic cap-row indexing is generalized.

The result is a necessary period condition, not a cap construction or an
exclusion of2736-step returns.
-/
namespace NeutralNineCap.EightBulkCutPeriod

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/- These names refer to the exact previously checked proofs. No physical
frame, normalization or bulk-word congruence proof is duplicated. -/
macro "existingEightCutWordCongr" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkCuts
    `NeutralNineCap.EightBulkCuts.base_word_congr))

macro "existingEightCutFrameCongr" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkCuts
    `NeutralNineCap.EightBulkCuts.base_frame_congr))

macro "existingEightCutWordNext" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkCuts
    `NeutralNineCap.EightBulkCuts.base_word_next))

private theorem return_indices_multiple (k r t : Nat)
    (hk : 0<k) (ht : t<304*k) :
    let u := (t+304*k-cutShift r)%(304*k)
    u<304*k ∧
    (u+cutShift r)%304=t%304 ∧
    (u+1+cutShift r)%304=(t+1)%304 ∧
    (u+1)%(304*k)=(((t+1)%(304*k)+304*k-cutShift r)%(304*k)) := by
  let p := 304*k
  let d := cutShift r
  let u := (t+p-d)%p
  have hp : 0<p := by dsimp only [p]; omega
  have hd0 : d<304 := Nat.mod_lt _ (by decide)
  have hd : d≤p := by dsimp only [p]; omega
  have hpmod : p%304=0 := Nat.mul_mod_right 304 k
  have hdiv : 304∣p := ⟨k,rfl⟩
  have hcancel : t+p-d+d=t+p := by omega
  have hu : (u+d)%304=t%304 := by
    change ((t+p-d)%p+d)%304=t%304
    calc
      ((t+p-d)%p+d)%304 = ((t+p-d)%p%304+d%304)%304 :=
        Nat.add_mod _ _ _
      _ = ((t+p-d)%304+d%304)%304 := by
        rw [Nat.mod_mod_of_dvd _ hdiv]
      _ = (t+p-d+d)%304 := (Nat.add_mod _ _ _).symm
      _ = (t+p)%304 := by rw [hcancel]
      _ = t%304 := by
        rw [Nat.add_mod,hpmod]
        simp only [Nat.add_zero,Nat.mod_mod]
  have hz : (u+1+d)%304=(t+1)%304 := by
    calc
      (u+1+d)%304 = (u+d+1)%304 := by congr 1; omega
      _ = ((u+d)%304+1%304)%304 := Nat.add_mod _ _ _
      _ = (t%304+1%304)%304 := by rw [hu]
      _ = (t+1)%304 := (Nat.add_mod _ _ _).symm
  have hn : (u+1)%p=(((t+1)%p+p-d)%p) := by
    change (((t+p-d)%p+1)%p)=(((t+1)%p+p-d)%p)
    rw [Nat.add_sub_assoc hd,Nat.add_sub_assoc hd]
    rw [Nat.mod_add_mod,Nat.mod_add_mod]
    congr 1
    omega
  exact ⟨Nat.mod_lt _ hp,hu,hz,hn⟩

/-- The complete cap-row cycle is transported by the same inverse time
shift for every positive number of304-step clock laps. All independent
rows, actual physical frames and the closing edge are retained. -/
theorem returning_right_caps_multiple_to_zero (k r : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : ReturningRightCapsAt (304*k) r R) :
    EightBulkMass.ReturningRightCaps (304*k) (backShiftCaps (304*k) r R) := by
  intro t ht
  let u := (t+304*k-cutShift r)%(304*k)
  have hi := return_indices_multiple k r t hk ht
  have hh := h u hi.1
  have hf : rightFrameAtCut r u=EightBulkRotation.rightFrameAt t :=
    (right_frame_time r u).trans
      (existingEightCutFrameCongr (u+cutShift r) t hi.2.1)
  have hw : wordAt r u=word t :=
    (wordAt_time r u).trans (existingEightCutWordCongr (u+cutShift r) t hi.2.1)
  have hz : wordAt r (u+1)=word (EightBulkRotation.next t) :=
    ((wordAt_time r (u+1)).trans
      (existingEightCutWordCongr (u+1+cutShift r) (t+1) hi.2.2.1)).trans
        (existingEightCutWordNext t).symm
  change Accept (EightBulkRotation.rightFrameAt t)
    (word t++R u)
    (word (EightBulkRotation.next t)++R (((t+1)%(304*k)+304*k-cutShift r)%(304*k)))
  have hn : (u+1)%(304*k)=(((t+1)%(304*k)+304*k-cutShift r)%(304*k)) := hi.2.2.2
  rw [hf,hw,hz,hn] at hh
  exact hh

/-- The existing scalar mass theorem now constrains every spatial cut.
No constant-width, nonempty-tail or equality-of-independent-rows premise
is added. The zero-lap arithmetic case is stated explicitly as well. -/
theorem returning_right_caps_laps_divisible9_all_cuts (k r : Nat)
    (R : Nat → List Nat) (h : ReturningRightCapsAt (304*k) r R) : 9∣k := by
  by_cases hk : k=0
  · subst k
    exact ⟨0,rfl⟩
  · exact EightBulkPeriod.returning_right_caps_laps_divisible9 k
      (backShiftCaps (304*k) r R)
      (returning_right_caps_multiple_to_zero k r R (by omega) h)

/-- A complete returned right cap at any spatial cut therefore has a
period divisible by2736 whenever it closes after whole304-step laps. -/
theorem returning_right_caps_period_divisible2736_all_cuts (k r : Nat)
    (R : Nat → List Nat) (h : ReturningRightCapsAt (304*k) r R) :
    2736∣304*k := by
  by_cases hk : k=0
  · subst k
    exact ⟨0,rfl⟩
  · exact EightBulkPeriod.returning_right_caps_period_divisible2736 k
      (backShiftCaps (304*k) r R)
      (returning_right_caps_multiple_to_zero k r R (by omega) h)

/-- Positive complete returns at every cut require at least2736 steps.
This necessary lower bound makes no claim that a cap exists there. -/
theorem returning_right_caps_minimum_period_all_cuts (k r : Nat)
    (R : Nat → List Nat) (hk : 0<k) (h : ReturningRightCapsAt (304*k) r R) :
    2736≤304*k := by
  exact EightBulkPeriod.returning_right_caps_minimum_period k
    (backShiftCaps (304*k) r R) hk
    (returning_right_caps_multiple_to_zero k r R hk h)

#print axioms returning_right_caps_multiple_to_zero
#print axioms returning_right_caps_laps_divisible9_all_cuts
#print axioms returning_right_caps_period_divisible2736_all_cuts
#print axioms returning_right_caps_minimum_period_all_cuts

end NeutralNineCap.EightBulkCutPeriod
