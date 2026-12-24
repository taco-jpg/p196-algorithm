import P196.X07AdaptiveZeros.Potential

/-!
Exact obstruction to improving the 3/4 rate in the requested joint relaxation.
The outer clock and the two fronts share the actual overflow bit, but their
three incoming bits remain independent. Every front update reuses `frontStep`.
No abstract path or cycle below is asserted to have an ordinary decimal lift.
The physical front theorem still requires input span at least two.
-/

namespace X07AdaptiveZeros.JointCycle

structure State where
  outer : Nat
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

structure Input where
  outer : Bool
  left : Bool
  right : Bool
  deriving DecidableEq, Repr

def Valid (s : State) : Prop :=
  0 < s.outer ∧ s.outer ≤ 18 ∧ s.left ≤ 18 ∧ s.right ≤ 18

instance (s : State) : Decidable (Valid s) :=
  inferInstanceAs (Decidable
    (0 < s.outer ∧ s.outer ≤ 18 ∧ s.left ≤ 18 ∧ s.right ≤ 18))

/-- The joint relaxation specified for the rate search. -/
def step (s : State) (u : Input) : State × Nat :=
  let g := (s.outer + u.outer.toNat) / 10
  let outer := if g = 0 then 2 * s.outer + u.outer.toNat
    else s.outer + 1 - 10 * (s.outer / 10)
  let cost := g + if g = 0 then
    (s.left + u.left.toNat) / 10 + (s.right + u.right.toNat) / 10
    else 0
  (⟨outer, frontStep g s.left u.left.toNat,
    frontStep g s.right u.right.toNat⟩, cost)

def run : State → List Input → State × Nat
  | s, [] => (s, 0)
  | s, u :: us =>
      let first := step s u
      let rest := run first.1 us
      (rest.1, first.2 + rest.2)

def initial : State := ⟨8, 3, 5⟩
def s0 : State := ⟨8, 1, 1⟩
def s1 : State := ⟨17, 2, 2⟩
def s2 : State := ⟨8, 2, 2⟩
def s3 : State := ⟨17, 4, 4⟩
def s4 : State := ⟨8, 4, 4⟩
def s5 : State := ⟨17, 9, 9⟩
def s6 : State := ⟨8, 9, 9⟩
def s7 : State := ⟨17, 1, 1⟩

def zeroInput : Input := ⟨false, false, false⟩
def growInput : Input := ⟨true, false, false⟩
def oneInput : Input := ⟨true, true, true⟩

def cycleInputs : List Input :=
  [growInput, zeroInput, growInput, zeroInput,
   oneInput, zeroInput, oneInput, zeroInput]

def entryInputs : List Input :=
  [oneInput, zeroInput, ⟨true, false, true⟩,
   zeroInput, growInput, zeroInput]

theorem cycle_certificate :
    cycleInputs.length = 8 ∧ run s0 cycleInputs = (s0, 6) := by
  decide

theorem initial_reaches_cycle :
    entryInputs.length = 6 ∧ run initial entryInputs = (s0, 3) := by
  decide

theorem cycle_edges :
    step s0 growInput = (s1, 0) ∧
    step s1 zeroInput = (s2, 1) ∧
    step s2 growInput = (s3, 0) ∧
    step s3 zeroInput = (s4, 1) ∧
    step s4 oneInput = (s5, 0) ∧
    step s5 zeroInput = (s6, 1) ∧
    step s6 oneInput = (s7, 2) ∧
    step s7 zeroInput = (s0, 1) := by
  decide

/-- Any scaled integer potential bounding every admitted joint edge has rate
at least 3/4. The potential may depend jointly on all three state coordinates. -/
theorem joint_potential_rate_lower_bound (weight allowance : Int)
    (potential : State → Int)
    (hbound : ∀ s u, Valid s →
      weight * ((step s u).2 : Int) + potential (step s u).1 ≤
        potential s + allowance) :
    3 * weight ≤ 4 * allowance := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := cycle_edges
  have h0 := hbound s0 growInput (by decide)
  have h1 := hbound s1 zeroInput (by decide)
  have h2 := hbound s2 growInput (by decide)
  have h3 := hbound s3 zeroInput (by decide)
  have h4 := hbound s4 oneInput (by decide)
  have h5 := hbound s5 zeroInput (by decide)
  have h6 := hbound s6 oneInput (by decide)
  have h7 := hbound s7 zeroInput (by decide)
  rw [e0] at h0
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  rw [e4] at h4
  rw [e5] at h5
  rw [e6] at h6
  rw [e7] at h7
  simp only [Int.natCast_zero, Int.natCast_one, Int.mul_zero, Int.mul_one,
    Int.zero_add] at h0 h1 h2 h3 h4 h5 h6 h7
  omega

theorem no_strictly_better_joint_potential (weight allowance : Int)
    (potential : State → Int) (hstrict : 4 * allowance < 3 * weight) :
    ¬ (∀ s u, Valid s →
      weight * ((step s u).2 : Int) + potential (step s u).1 ≤
        potential s + allowance) := by
  intro h
  have hrate := joint_potential_rate_lower_bound weight allowance potential h
  omega

#print axioms cycle_certificate
#print axioms initial_reaches_cycle
#print axioms cycle_edges
#print axioms joint_potential_rate_lower_bound
#print axioms no_strictly_better_joint_potential

end X07AdaptiveZeros.JointCycle
