import P196.Actual196BSecondNongrowingElevenAncestryCore

/-!
A symbolic next-layer rule for the saved512-word growing root1 family.
An interior target coefficient from1 through17 always has a valid nongrowing
inverse step at binary incoming ports. The formula is proved uniformly and
then applied to the entire family, without inverse-query enumeration.

The guaranteed predecessor is a locally compatible prefix, not a claim of
actual196 reachability. The same-word next-prefix restriction and the absent
growing alternative when b2=0 are retained. Strict compilation remains pending.
-/
namespace Actual196BSecondNongrowingRootOneInteriorInverse

open SevenColumn Agent124.FastPred

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def interiorPredecessor : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | v :: p, x, y =>
      (10 * y + (v - x) / 2) ::
        interiorPredecessor p y ((v - x) % 2)

/-- One uniform nongrowing step; every possible incoming binary port is kept. -/
theorem interior_inverse_ports (v x y : Nat)
    (hv : 1 ≤ v) (hV : v ≤ 17) (hx : x < 2) (hy : y < 2) :
    let a := 10 * y + (v - x) / 2
    let z := (v - x) % 2
    a < 19 ∧ z < 2 ∧ carry a x = y ∧ carry a z = y ∧
      v = lowDigit a x + lowDigit a z := by
  dsimp only
  have hquot : (v - x) / 2 ≤ 8 := by omega
  have hrem : (v - x) % 2 < 2 := Nat.mod_lt _ (by decide)
  have hsplit : v = 2 * ((v - x) / 2) + x + (v - x) % 2 := by
    omega
  have hleft : (v - x) / 2 + x < 10 := by omega
  have hright : (v - x) / 2 + (v - x) % 2 < 10 := by omega
  unfold carry lowDigit
  omega

theorem interior_noOverflow (p : List Nat) :
    ∀ x y, (∀ v, v ∈ p → 1 ≤ v ∧ v ≤ 17) →
      x < 2 → y < 2 →
      NoOverflow p (interiorPredecessor p x y) x y := by
  induction p with
  | nil =>
      intro x y _hp _hx _hy
      exact NoOverflow.nil x y
  | cons v p ih =>
      intro x y hp hx hy
      have hv : 1 ≤ v ∧ v ≤ 17 := hp v (by simp)
      have htail : ∀ w, w ∈ p → 1 ≤ w ∧ w ≤ 17 := by
        intro w hw
        exact hp w (by simp only [List.mem_cons]; exact Or.inr hw)
      obtain ⟨ha,hz,hlow,hhigh,hout⟩ :=
        interior_inverse_ports v x y hv.1 hv.2 hx hy
      change NoOverflow (v :: p)
        ((10 * y + (v - x) / 2) ::
          interiorPredecessor p y ((v - x) % 2)) x y
      refine NoOverflow.cons ha hz hhigh hout ?_
      rw [hlow]
      exact ih y ((v - x) % 2) htail hy hz

def familyWord (b2 b3 b4 b5 b6 b7 b8 b9 b10 : Nat) : List Nat :=
  [9,14,1+9*b2,2+9*b3,4+9*b4,2+9*b5,8+9*b6,
    8+9*b7,1+9*b8,8+9*b9,1+9*b10]

/-- No member of the saved growing family has an empty next inverse list. -/
theorem family_nongrowing_mem (b2 b3 b4 b5 b6 b7 b8 b9 b10 : Nat)
    (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1)
    (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) (h7 : b7 ≤ 1)
    (h8 : b8 ≤ 1) (h9 : b9 ≤ 1) (h10 : b10 ≤ 1) :
    interiorPredecessor (familyWord b2 b3 b4 b5 b6 b7 b8 b9 b10) 0 0 ∈
      pred2 (familyWord b2 b3 b4 b5 b6 b7 b8 b9 b10) := by
  have hs : ∀ v, v ∈ familyWord b2 b3 b4 b5 b6 b7 b8 b9 b10 →
      1 ≤ v ∧ v ≤ 17 := by
    intro v hv
    simp only [familyWord, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> omega
  have h := interior_noOverflow
    (familyWord b2 b3 b4 b5 b6 b7 b8 b9 b10) 0 0 hs (by decide) (by decide)
  apply longCompatible_mem_pred2
  exact LongCompatible.noOverflow (a := 4) (by decide) h

theorem family_predecessor_first_three (b2 b3 b4 b5 b6 b7 b8 b9 b10 : Nat)
    (h2 : b2 ≤ 1) :
    (interiorPredecessor (familyWord b2 b3 b4 b5 b6 b7 b8 b9 b10) 0 0).take 3 =
      [4,17,4*b2] := by
  have hb : b2 = 0 ∨ b2 = 1 := by omega
  rcases hb with rfl | rfl <;> rfl

/-- The b2=0 half cannot use the shifted growing predecessor mode. -/
theorem ovPred2_family_zero_empty (b3 b4 b5 b6 b7 b8 b9 b10 : Nat) :
    ovPred2 (familyWord 0 b3 b4 b5 b6 b7 b8 b9 b10) = [] := by
  rfl

/-- Combined exact next-layer constraints, without a realizability assertion. -/
theorem family_next_constraints (b2 b3 b4 b5 b6 b7 b8 b9 b10 : Nat)
    (h2 : b2 ≤ 1) (h3 : b3 ≤ 1) (h4 : b4 ≤ 1)
    (h5 : b5 ≤ 1) (h6 : b6 ≤ 1) (h7 : b7 ≤ 1)
    (h8 : b8 ≤ 1) (h9 : b9 ≤ 1) (h10 : b10 ≤ 1) :
    interiorPredecessor (familyWord b2 b3 b4 b5 b6 b7 b8 b9 b10) 0 0 ∈
        pred2 (familyWord b2 b3 b4 b5 b6 b7 b8 b9 b10) ∧
      (interiorPredecessor (familyWord b2 b3 b4 b5 b6 b7 b8 b9 b10) 0 0).take 3 =
        [4,17,4*b2] ∧
      (b2 = 0 →
        ovPred2 (familyWord b2 b3 b4 b5 b6 b7 b8 b9 b10) = []) := by
  refine ⟨family_nongrowing_mem b2 b3 b4 b5 b6 b7 b8 b9 b10
    h2 h3 h4 h5 h6 h7 h8 h9 h10,
    family_predecessor_first_three b2 b3 b4 b5 b6 b7 b8 b9 b10 h2, ?_⟩
  intro hb
  subst b2
  exact ovPred2_family_zero_empty b3 b4 b5 b6 b7 b8 b9 b10

#print axioms family_next_constraints

end Actual196BSecondNongrowingRootOneInteriorInverse
