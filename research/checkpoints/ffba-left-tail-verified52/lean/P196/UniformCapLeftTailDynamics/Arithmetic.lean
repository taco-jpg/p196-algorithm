import P196.UniformCapGluing.LeftTail

/-! Three linked physical tail rows force exact values for the two
scalar phases at which the shifted moving row supplies a stronger pin.
All carry variables in applications are the actual prefix exits. -/
namespace UniformCapLeftTailDynamics

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The scalar output of the exact uniform normalizations. -/
def nextBulk (u : Nat) : Nat := 2*((u+u/10)%10)

private theorem three_edge_checked :
    ∀ u : Fin 19, ∀ x : Fin 19, ∀ a : Fin 2, ∀ b : Fin 2,
    let v := nextBulk u.val
    let z := (u.val+(x.val+a.val)/10)%10+(x.val+u.val/10)%10
    let w := (z+b.val)%10+(z+v/10)%10
    (u.val=4 ∨ u.val=14) → (z+b.val)/10=v/10 →
    w%9=nextBulk v%9 →
    z=v ∧ w=nextBulk v ∧ b.val=v/10 ∧
    x.val%9=u.val%9 ∧ x.val≠9 := by
  decide +kernel

/-- A shifted moving row, an unshifted stationary row, and the following
shifted stationary collar law pin both intermediate tails when the source
bulk is 4 or 14. The original source can differ from its bulk by nine;
the conclusion does not replace that source by the uniform value. -/
theorem shifted_three_edge_pin (u x a b x' x'' : Nat)
    (hu : u=4 ∨ u=14) (hx : x≤18) (ha : a≤1) (hb : b≤1)
    (hfirst : x'=(u+(x+a)/10)%10+(x+u/10)%10)
    (hsecond : x''=(x'+b)%10+(x'+nextBulk u/10)%10)
    (hcarry : (x'+b)/10=nextBulk u/10)
    (hresidue : x''%9=nextBulk (nextBulk u)%9) :
    x'=nextBulk u ∧ x''=nextBulk (nextBulk u) ∧
    b=nextBulk u/10 ∧ x%9=u%9 ∧ x≠9 := by
  have hub : u<19 := by rcases hu with rfl|rfl <;> decide
  have h := three_edge_checked ⟨u,hub⟩ ⟨x,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩
  dsimp only at h
  rw [← hfirst,← hsecond] at h
  exact h hu hcarry hresidue

/-- Exact source alternatives for the same linked three-row conclusion. -/
theorem shifted_three_edge_source (u x a b x' x'' : Nat)
    (hu : u=4 ∨ u=14) (hx : x≤18) (ha : a≤1) (hb : b≤1)
    (hfirst : x'=(u+(x+a)/10)%10+(x+u/10)%10)
    (hsecond : x''=(x'+b)%10+(x'+nextBulk u/10)%10)
    (hcarry : (x'+b)/10=nextBulk u/10)
    (hresidue : x''%9=nextBulk (nextBulk u)%9) :
    (u=4 ∧ (x=4 ∨ x=13)) ∨ (u=14 ∧ (x=5 ∨ x=14)) := by
  have h := shifted_three_edge_pin u x a b x' x'' hu hx ha hb
    hfirst hsecond hcarry hresidue
  rcases hu with rfl|rfl <;> omega

private theorem uniform_source_checked :
    ∀ u : Fin 19, ∀ a : Fin 2, ∀ q : Fin 10, ∀ b : Fin 2,
    let v := nextBulk u.val
    let z := (u.val+a.val)%10+q.val
    let w := (z+b.val)%10+(z+v/10)%10
    (u.val=4 ∨ u.val=14) → (z+b.val)/10=v/10 →
    w%9=nextBulk v%9 →
    z=v ∧ w=nextBulk v ∧ b.val=v/10 := by
  decide +kernel

/-- Once a stationary shifted row's actual tail equals bulk 4 or 14,
the two subsequent rows remain pinned. Only the preceding normalized
digit bound is needed, so this arithmetic also permits a physical padding
digit when the cap consists of one coefficient. -/
theorem uniform_source_three_edge_pin (u a q b x' x'' : Nat)
    (hu : u=4 ∨ u=14) (ha : a≤1) (hq : q≤9) (hb : b≤1)
    (hfirst : x'=(u+a)%10+q)
    (hsecond : x''=(x'+b)%10+(x'+nextBulk u/10)%10)
    (hcarry : (x'+b)/10=nextBulk u/10)
    (hresidue : x''%9=nextBulk (nextBulk u)%9) :
    x'=nextBulk u ∧ x''=nextBulk (nextBulk u) ∧ b=nextBulk u/10 := by
  have hub : u<19 := by rcases hu with rfl|rfl <;> decide
  have h := uniform_source_checked ⟨u,hub⟩ ⟨a,by omega⟩ ⟨q,by omega⟩ ⟨b,by omega⟩
  dsimp only at h
  rw [← hfirst,← hsecond] at h
  exact h hu hcarry hresidue

#print axioms shifted_three_edge_pin
#print axioms shifted_three_edge_source
#print axioms uniform_source_three_edge_pin
end UniformCapLeftTailDynamics
