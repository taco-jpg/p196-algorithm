import P196.CarryArithmetic.SpatialWeightsMod198.Rows

/-! The public covariance predicate uses arbitrary actual cyclic carries
and the two literal decimal digit sums. The checked witnesses merely
compute those unique carries; they are not an additional public premise. -/

namespace PaperSpatialWeightsMod198

open PaperBulkLinearCharges MovingCorridorFlux PaperAffineRuns

def ActualCovariance (M : Int) (x : Nat → Int) : Prop :=
  ∀ tag, validTag tag = true → ∀ a d : Nat → Int,
    CyclicCarry true (input tag) a → CyclicCarry false (input tag) d →
      ∀ e : Nat → Int, CyclicCarry false (actualStep (clock tag) (input tag) a d) e →
        Cong M (charge x (nextPhase tag) (actualStep (clock tag) (input tag) a d) e)
          (multiplier tag * charge x (phase tag) (input tag) d)

def ComputedCovariance (M : Int) (x : Nat → Int) : Prop :=
  ∀ tag, validTag tag = true → Cong M (signature x tag) 0

def Feasible (M : Nat) : Prop :=
  ∃ x : Nat → Int, x 0 = 1 ∧ ActualCovariance M x

def CarryDataVerified : Prop :=
  ∀ tag, validTag tag = true → witnessOK tag (witness tag) = true

theorem charge_congr (x : Nat → Int) (t : Nat) (P Q d e : Nat → Int)
    (hP : ∀ j, j < 48 → P j = Q j) (hd : ∀ j, j < 48 → d j = e j) :
    charge x t P d = charge x t Q e := by
  apply sum_congr
  intro j hj
  rw [hP j hj, hd j hj]

theorem actualStep_congr (g : Bool) (P a d a' d' : Nat → Int)
    (ha : ∀ j, j < 48 → a j = a' j) (hd : ∀ j, j < 48 → d j = d' j) :
    ∀ j, j < 48 → actualStep g P a d j = actualStep g P a' d' j := by
  intro j hj
  simp only [actualStep, ha j hj, hd j hj, hd (next48 false j) (next48_bound false j)]

theorem actual_covariance_implies_computed (hdata : CarryDataVerified)
    (M : Int) (x : Nat → Int) (h : ActualCovariance M x) : ComputedCovariance M x := by
  intro tag hv
  have hd := witnessOK_semantics tag (witness tag) (hdata tag hv)
  have hh := h tag hv (bit (witness tag).ascending) (oldD tag) hd.2.1 hd.2.2.1
    (newD tag) hd.2.2.2.2
  simpa only [signature, newRow, output, Cong, Int.sub_zero] using hh

theorem computed_covariance_implies_actual (hdata : CarryDataVerified)
    (M : Int) (x : Nat → Int) (h : ComputedCovariance M x) : ActualCovariance M x := by
  intro tag hv a d ha hd e he
  have hw := witnessOK_semantics tag (witness tag) (hdata tag hv)
  have hanchor : ∃ k, k < 48 ∧ input tag k ≠ 9 := ⟨0, by decide, hw.1.1⟩
  have hae := cyclicCarry_unique true (input tag) a (bit (witness tag).ascending)
    hanchor ha hw.2.1
  have hde := cyclicCarry_unique false (input tag) d (oldD tag)
    hanchor hd hw.2.2.1
  have hstep : ∀ j, j < 48 → actualStep (clock tag) (input tag) a d j = newRow tag j :=
    actualStep_congr (clock tag) (input tag) a d (bit (witness tag).ascending) (oldD tag) hae hde
  have he' : CyclicCarry false (newRow tag) e := by
    refine ⟨he.1, ?_⟩
    intro j hj
    rw [← hstep j hj]
    exact he.2 j hj
  have hee := cyclicCarry_unique false (newRow tag) e (newD tag)
    ⟨(witness tag).nextAnchor, hw.1.2.1, hw.1.2.2⟩ he' hw.2.2.2.2
  have hleft := charge_congr x (nextPhase tag) _ _ e (newD tag) hstep hee
  have hright := charge_congr x (phase tag) (input tag) (input tag) d (oldD tag)
    (fun _ _ => rfl) hde
  rw [hleft, hright]
  simpa only [signature, Cong, Int.sub_zero] using h tag hv

theorem actual_computed_iff (hdata : CarryDataVerified) (M : Int) (x : Nat → Int) :
    ActualCovariance M x ↔ ComputedCovariance M x :=
  ⟨actual_covariance_implies_computed hdata M x,
    computed_covariance_implies_actual hdata M x⟩

end PaperSpatialWeightsMod198
