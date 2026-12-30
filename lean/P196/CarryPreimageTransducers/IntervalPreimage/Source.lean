import P196.CarryPreimageTransducers.IntervalPreimage.Domains
import P196.CarryPreimageTransducers.Repeated101100Exterior.Graph

/-! Exact bridges to the existing all-base local source relation and the
original MultiCounterJunction.TStep. Empty domains exclude even unclosed
actual temporal paths, hence every time-closed source PositionEdge. -/

namespace P196.PaperIntervalPreimage

open PaperRepeated101100Exterior
open MultiCounterJunction

def frame (g : Bool) (s : Port) : Frame := ⟨g, s.low, s.high, s.digit⟩
def portFrames (g : Nat → Bool) (s : Nat → Port) (t : Nat) : Frame := frame (g t) (s t)

theorem frame_valid (b : Nat) (g : Bool) (s : Port) (hv : validPort b g s) :
    (frame g s).Valid b := by
  dsimp only [Frame.Valid, frame]
  obtain ⟨hl, hh, hd, _⟩ := hv
  omega

theorem carryBit_cast (c : Bool) : carryBit c = (PaperRepeated101100.bit c : Int) := by
  cases c <;> rfl

theorem legalRange_nat_iff (b : Nat) (hb : 2 ≤ b) (x : Nat) :
    (legalRange (b : Int)).Contains x ↔ x ≤ 2 * b - 2 := by
  dsimp only [legalRange, Interval.Contains]
  omega

theorem value_nat_cast (b : Nat) (g : Bool) (s : Port) (x : Nat) (c : Bool) :
    value (b : Int) (frame g s) x c = (nextCoefficient b g s x c : Int) := by
  cases g <;>
    simp only [value, frame, nextCoefficient, Bool.false_eq_true, if_false, if_true,
      carryBit_cast, Int.natCast_add, Int.ofNat_emod]

theorem transition_local_iff (b : Nat) (hb : 2 ≤ b) (g : Bool) (s : Port)
    (x y : Nat) (c : Bool) :
    Transition (b : Int) (frame g s) x c y ↔ LocalStep b g s x c y := by
  have hq : ((x : Int) + carryBit c) / (b : Int) = (s.high : Int) ↔
      (x + PaperRepeated101100.bit c) / b = s.high := by
    rw [carryBit_cast, ← Int.natCast_add, ← Int.ofNat_ediv]
    omega
  have hy : (y : Int) = value (b : Int) (frame g s) x c ↔
      y = nextCoefficient b g s x c := by
    rw [value_nat_cast]
    omega
  change ((legalRange (b : Int)).Contains x ∧ (legalRange (b : Int)).Contains y ∧
      ((x : Int) + carryBit c) / (b : Int) = (s.high : Int) ∧
        (y : Int) = value (b : Int) (frame g s) x c) ↔ _
  rw [legalRange_nat_iff b hb, legalRange_nat_iff b hb, hq, hy]
  rfl

def LocalTrajectory (b p : Nat) (g : Nat → Bool) (s : Nat → Port)
    (X : Nat → Nat) (C : Nat → Bool) : Prop :=
  (∀ t, t ≤ p → X t ≤ 2 * b - 2) ∧
    ∀ t, t < p → LocalStep b (g t) (s t) (X t) (C t) (X (t + 1))

theorem local_trajectory_cast (b p : Nat) (hb : 2 ≤ b) (g : Nat → Bool) (s : Nat → Port)
    (X : Nat → Nat) (C : Nat → Bool) :
    Trajectory (b : Int) (portFrames g s) 0 p (fun t => (X t : Int)) C ↔
      LocalTrajectory b p g s X C := by
  simp only [Trajectory, LocalTrajectory, Nat.zero_add, portFrames,
    legalRange_nat_iff b hb, transition_local_iff b hb]

theorem trajectory_to_nat (b p : Nat) (hb : 2 ≤ b) (g : Nat → Bool) (s : Nat → Port)
    (X : Nat → Int) (C : Nat → Bool)
    (ht : Trajectory (b : Int) (portFrames g s) 0 p X C) :
    LocalTrajectory b p g s (fun t => (X t).toNat) C := by
  have hcast (t : Nat) (ht' : t ≤ p) : ((X t).toNat : Int) = X t :=
    Int.toNat_of_nonneg (ht.1 t ht').1
  refine ⟨?_, ?_⟩
  · intro t ht'
    apply (legalRange_nat_iff b hb _).mp
    rw [hcast t ht']
    exact ht.1 t ht'
  · intro t ht'
    apply (transition_local_iff b hb (g t) (s t) _ _ (C t)).mp
    rw [hcast t (by omega), hcast (t + 1) (by omega)]
    simpa only [Nat.zero_add, portFrames] using ht.2 t ht'

/-- The computed domain is also complete for the pre-existing natural
coefficient source relation, with all temporal carry choices retained. -/
theorem full_domain_local_iff (b p : Nat) (hb : 2 ≤ b) (g : Nat → Bool) (s : Nat → Port)
    (hv : ∀ t, t < p → validPort b (g t) (s t)) (x : Nat) :
    Contains (suffixDomain (b : Int) (portFrames g s) p 0) (x : Int) ↔
      ∃ X C, X 0 = x ∧ LocalTrajectory b p g s X C := by
  have hframe : ∀ t, t < p → (portFrames g s t).Valid b :=
    fun t ht => frame_valid b (g t) (s t) (hv t ht)
  rw [suffix_domain_exact (b : Int) (portFrames g s) (by omega) p 0 (by omega) hframe,
    Nat.sub_zero]
  constructor
  · rintro ⟨X, C, hx, ht⟩
    refine ⟨fun t => (X t).toNat, C, ?_, trajectory_to_nat b p hb g s X C ht⟩
    change (X 0).toNat = x
    rw [hx]
    rfl
  · rintro ⟨X, C, hx, ht⟩
    exact ⟨fun t => (X t : Int), C, congrArg (fun n : Nat => (n : Int)) hx,
      (local_trajectory_cast b p hb g s X C).mpr ht⟩

theorem full_domain_local_empty_iff (b p : Nat) (hb : 2 ≤ b)
    (g : Nat → Bool) (s : Nat → Port)
    (hv : ∀ t, t < p → validPort b (g t) (s t)) :
    suffixDomain (b : Int) (portFrames g s) p 0 = [] ↔
      ¬∃ X C, LocalTrajectory b p g s X C := by
  rw [full_domain_empty_iff (b : Int) (portFrames g s) (by omega) p
    (fun t ht => frame_valid b (g t) (s t) (hv t ht))]
  constructor
  · intro h ⟨X, C, ht⟩
    exact h ⟨fun t => (X t : Int), C, (local_trajectory_cast b p hb g s X C).mpr ht⟩
  · intro h ⟨X, C, ht⟩
    exact h ⟨fun t => (X t).toNat, C, trajectory_to_nat b p hb g s X C ht⟩

theorem actual_step_local {b x y : Nat} {g : Bool} {s o : TState}
    (hx : x ≤ 2 * b - 2) (hy : y ≤ 2 * b - 2)
    (ht : TStep b (PaperRepeated101100.bit g) x y s o) :
    LocalStep b g (quotientPort g s) x (decide (o.h = 1)) y := by
  obtain ⟨c, hs, hc⟩ := source_step_of_tstep hx hy ht
  have he : decide (o.h = 1) = c := by rw [hc]; cases c <;> rfl
  simpa only [he] using hs.1

theorem actual_path_start_mem (b p : Nat) (hb : 2 ≤ b) (g : Nat → Bool)
    (s o : Nat → TState) (X : Nat → Nat)
    (hv : ∀ t, t < p → validPort b (g t) (quotientPort (g t) (s t)))
    (hbound : ∀ t, t ≤ p → X t ≤ 2 * b - 2)
    (hsteps : ∀ t, t < p → TStep b (PaperRepeated101100.bit (g t))
      (X t) (X (t + 1)) (s t) (o t)) :
    Contains (suffixDomain (b : Int)
      (portFrames g (fun t => quotientPort (g t) (s t))) p 0) (X 0 : Int) := by
  apply (full_domain_local_iff b p hb g _ hv (X 0)).mpr
  refine ⟨X, fun t => decide ((o t).h = 1), rfl, hbound, ?_⟩
  intro t ht
  exact actual_step_local (hbound t (by omega)) (hbound (t + 1) (by omega)) (hsteps t ht)

theorem empty_excludes_actual_path (b p : Nat) (hb : 2 ≤ b) (g : Nat → Bool)
    (s : Nat → TState)
    (hv : ∀ t, t < p → validPort b (g t) (quotientPort (g t) (s t)))
    (he : suffixDomain (b : Int) (portFrames g (fun t => quotientPort (g t) (s t))) p 0 = []) :
    ¬∃ (X : Nat → Nat) (o : Nat → TState), (∀ t, t ≤ p → X t ≤ 2 * b - 2) ∧
      ∀ t, t < p → TStep b (PaperRepeated101100.bit (g t))
        (X t) (X (t + 1)) (s t) (o t) := by
  rintro ⟨X, o, hbnd, hs⟩
  have hm := actual_path_start_mem b p hb g s o X hv hbnd hs
  rw [he] at hm
  exact contains_nil _ hm

def cutPort (p : Nat) (s : PositionState p) (t : Nat) : Port :=
  if h : t < p then s ⟨t, h⟩ else ⟨0, 0, 0⟩

def sourceDomain (b p : Nat) (g : Nat → Bool) (s : PositionState p) : List Interval :=
  suffixDomain (b : Int) (portFrames g (cutPort p s)) p 0

theorem positionColumn_start_mem (b p : Nat) (hb : 2 ≤ b) (g : Nat → Bool)
    (s o : PositionState p) (A : PositionColumn b p g s o) :
    Contains (sourceDomain b p g s) (A.coefficient 0 : Int) := by
  have hv : ∀ t, t < p → validPort b (g t) (cutPort p s t) := by
    intro t ht
    simpa only [cutPort, dif_pos ht] using A.source_valid ⟨t, ht⟩
  apply (full_domain_local_iff b p hb g (cutPort p s) hv (A.coefficient 0)).mpr
  refine ⟨A.coefficient, A.carry, rfl, A.bounded, ?_⟩
  intro t ht
  simpa only [cutPort, dif_pos ht] using (A.steps t ht).1

/-- The source cut has no outgoing time-closed position edge whenever its
relaxed full-time interval domain is empty. No state or parameter cap. -/
theorem empty_excludes_positionEdge (b p : Nat) (hb : 2 ≤ b) (g : Nat → Bool)
    (s : PositionState p) (he : sourceDomain b p g s = []) :
    ∀ o, ¬PositionEdge b p g s o := by
  rintro o ⟨A⟩
  have hm := positionColumn_start_mem b p hb g s o A
  rw [he] at hm
  exact contains_nil _ hm

end P196.PaperIntervalPreimage
