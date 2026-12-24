import Std

/-!
Exact finite constraints for an overflowing source whose next paired word
has a nine-prefix.  Entries are source-index parity, the preceding source
coefficient, and the actual low/high carry ports.  The numerical relation
is the existing folded overflow emission and carry equation.  No ordinary
realization of arbitrary state paths is asserted.
-/
namespace X07AdaptiveZeros.RegularOverflowInverse

def regularNineStates : List (Nat × Nat × Nat × Nat) :=
  [(0,18,1,0),(0,18,1,1),(1,0,0,0),(1,0,0,1),(1,9,1,1),(0,9,0,0)]

def RegularNineState (parity p l h : Nat) : Prop :=
  (parity,p,l,h) ∈ regularNineStates

private theorem regular_nine_step_finite :
    ∀ z ∈ regularNineStates, ∀ x ∈ List.range 19, ∀ k ∈ [0,1],
      z.2.2.2=(x+k)/10 →
      (x+z.2.2.1)%10+(z.2.1+z.2.2.2)%10=9 →
      (1-z.1,x,(x+z.2.2.1)/10,k) ∈ regularNineStates := by decide

private theorem regular_nine_centre_finite :
    ∀ z ∈ regularNineStates, ∀ x ∈ List.range 19,
      x%2=0 → z.2.2.2=(x+z.2.2.1)/10 →
      (x+z.2.2.1)%10+(z.2.1+z.2.2.2)%10=18 →
      z.1=0 ∧ z.2.1=18 ∧ z.2.2.1=1 ∧ z.2.2.2=1 ∧ x=18 := by
  intro z hz x hx hp hh he
  have hx18 : x≤18 := by simp only [List.mem_range] at hx; omega
  rcases z with ⟨parity,p,l,h⟩
  change h=(x+l)/10 at hh
  change (x+l)%10+(p+h)%10=18 at he
  change parity=0 ∧ p=18 ∧ l=1 ∧ h=1 ∧ x=18
  simp only [regularNineStates,List.mem_cons,List.mem_nil_iff,or_false,
    Prod.mk.injEq] at hz
  rcases hz with hz|hz|hz|hz|hz|hz <;> omega

theorem regular_nine_start (h : Nat) (hh : h≤1) :
    RegularNineState 0 18 1 h := by
  have hc : h=0 ∨ h=1 := by omega
  rcases hc with rfl|rfl <;> unfold RegularNineState <;> decide

theorem regular_nine_step (parity p l h x k : Nat)
    (hz : RegularNineState parity p l h) (hx : x≤18) (hk : k≤1)
    (hh : h=(x+k)/10)
    (he : (x+l)%10+(p+h)%10=9) :
    RegularNineState (1-parity) x ((x+l)/10) k := by
  exact regular_nine_step_finite (parity,p,l,h) hz x (by simp; omega)
    k (by simp; omega) hh he

theorem regular_nine_centre (parity p l h x : Nat)
    (hz : RegularNineState parity p l h) (hx : x≤18) (hp : x%2=0)
    (hh : h=(x+l)/10)
    (he : (x+l)%10+(p+h)%10=18) :
    parity=0 ∧ p=18 ∧ l=1 ∧ h=1 ∧ x=18 := by
  exact regular_nine_centre_finite (parity,p,l,h) hz x (by simp; omega) hp hh he

theorem regular_nine_state_columns (parity p l h : Nat)
    (hz : RegularNineState parity p l h) :
    (parity=0 ∧ (p=9 ∨ p=18)) ∨ (parity=1 ∧ (p=0 ∨ p=9)) := by
  simp only [RegularNineState,regularNineStates,List.mem_cons,List.mem_nil_iff,
    or_false,Prod.mk.injEq] at hz
  omega

theorem regular_nine_parity_step (i : Nat) : (i+1)%2=1-i%2 := by omega

#print axioms regular_nine_start
#print axioms regular_nine_step
#print axioms regular_nine_centre
#print axioms regular_nine_state_columns
#print axioms regular_nine_parity_step
end X07AdaptiveZeros.RegularOverflowInverse
