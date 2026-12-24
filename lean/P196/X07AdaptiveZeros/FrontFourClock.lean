import P196.X07AdaptiveZeros.FrontFourBudget
import P196.X07AdaptiveZeros.RankRefinement

/-! Pending clock conversion of the strict rank budget. The pre-existing
outer potential absorbs the strict one-unit margin, reducing the overflow
allowance427 to425 while retaining weight183. No graph or finite clock
table is recomputed. A three-column admissible witness exposes the existing
actual clock theorem as a pure outer-two map inequality.

The strict finite rank certificate remains an explicit hypothesis. The
return arithmetic endpoint is conditional and does not assert that this
certificate, or P196, has been resolved. -/
namespace X07AdaptiveZeros.FrontFourClock
open DecimalDigits FoldedDecimal CarryHistory RunAncestry

theorem actual_outer_clock_step (q : Nat → Nat) (L : Nat) (ha : Admissible L q) :
    2*carry q L+outerPotential (nextColumns q L 0)≤outerPotential (q 0)+1 := by
  have h := outer_potential_step q L ha
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
  by_cases hg : carry q L=0
  · simp only [hg,if_true,Nat.mul_one] at h
    omega
  · have hg1 : carry q L=1 := by omega
    simp only [hg,if_false,Nat.mul_zero,Nat.add_zero] at h
    omega

theorem outer_two_first_of_equal_inner_carry (a b e c u : Nat)
    (h : (b+e)/10=(c+u)/10) :
    (outerTwoNext a b e).1=(outerTwoNext a c u).1 := by
  by_cases hg : (a+(c+u)/10)/10=0
  · simp [outerTwoNext,outerTwoCarry,h,hg]
  · simp [outerTwoNext,outerTwoCarry,h,hg]

/-- Reuse the actual clock theorem on [a,10*h,a], whose carry into the
last column is h. Its central coefficient is even, so all Admissible
conditions hold. Only its first emitted coefficient is transported. -/
theorem outer_two_clock_step (a b e : Nat)
    (ha : 0<a) (ha18 : a≤18) (hb : b≤18) (he : e≤1) :
    2*outerTwoCarry a b e+outerPotential (outerTwoNext a b e).1≤outerPotential a+1 := by
  let h := (b+e)/10
  have hbit : h≤1 := by dsimp only [h]; omega
  let q : Nat → Nat := fun i => if i=1 then 10*h else a
  have hq0 : q 0=a := by simp [q]
  have hq1 : q 1=10*h := by simp [q]
  have hq2 : q 2=a := by simp [q]
  have had : Admissible 3 q := by
    refine ⟨by decide,?_,?_,?_,?_⟩
    · simpa only [hq0] using ha
    · intro i hi
      dsimp only [q]
      split
      · omega
      · exact ha18
    · intro i hi
      have hi3 : i=0 ∨ i=1 ∨ i=2 := by omega
      rcases hi3 with rfl | rfl | rfl <;> simp [q]
    · intro i hi hmid
      have hi1 : i=1 := by omega
      subst i
      simp [q,Nat.mul_mod]
  have haDiv : a/10≤1 := by omega
  have hsynthetic : (10*h+a/10)/10=h := by omega
  have hc1 : carry q 1=a/10 := by
    simp only [carry,hq0,Nat.add_zero]
  have hc2 : carry q 2=h := by
    change (q 1+carry q 1)/10=h
    rw [hq1,hc1]
    exact hsynthetic
  have hc3 : carry q 3=outerTwoCarry a b e := by
    change (q 2+carry q 2)/10=(a+h)/10
    rw [hq2,hc2]
  have hmap := outer_two_actual_transition q 3 had (by decide)
  have hfirst := congrArg Prod.fst hmap.1
  change (outerTwoNext (q 0) (q 1) (carry q 1)).1=nextColumns q 3 0 at hfirst
  rw [hq0,hq1,hc1] at hfirst
  have hport : (b+e)/10=(10*h+a/10)/10 := by
    change h=(10*h+a/10)/10
    exact hsynthetic.symm
  have hout : (outerTwoNext a b e).1=nextColumns q 3 0 :=
    (outer_two_first_of_equal_inner_carry a b e (10*h) (a/10) hport).trans hfirst
  have hclock := actual_outer_clock_step q 3 had
  rw [hc3,←hout,hq0] at hclock
  exact hclock

theorem strict_clock_combination (E g Pold Pnext Uold Unext : Nat)
    (hstrict : 183*E+Pnext+1≤Pold+427*g)
    (hclock : 2*g+Unext≤Uold+1) :
    183*E+(Pnext+Unext)≤(Pold+Uold)+425*g := by omega

def StrictBudget (P : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ a b p f t v e u : Nat,
    0<a → a≤18 → b≤18 → p≤18 → f≤18 → t≤18 → v≤18 → e≤1 → u≤1 →
    let g := outerTwoCarry a b e
    let z := outerTwoNext a b e
    let zf := FrontFourCycle.frontFourStep g p f t v u
    183*frontPairErosion g p f ((t+(v+u)/10)/10) +
      P z.1 z.2 zf.1 zf.2.1 zf.2.2.1 zf.2.2.2+1 ≤
      P a b p f t v+427*g

def clockAdjusted (P : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (a b p f t v : Nat) : Nat :=
  P a b p f t v+outerPotential a

/-- The strict rank budget converts to the existing generic live-gap
interface, without an additional table or first-empty-time argument. -/
theorem strict_budget_to_clock_budget
    (P : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (hstrict : StrictBudget P) :
    FrontFourBudget 183 425 (clockAdjusted P) := by
  intro a b p f t v e u ha ha18 hb hp hf ht hv he hu
  have hs := hstrict a b p f t v e u ha ha18 hb hp hf ht hv he hu
  have hc := outer_two_clock_step a b e ha ha18 hb he
  dsimp only at hs
  dsimp only [clockAdjusted]
  exact strict_clock_combination _ _ _ _ _ _ hs hc

theorem clock_adjusted_initial
    (P : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (b p f t v : Nat) (hP : P 8 b p f t v=1) :
    clockAdjusted P 8 b p f t v=2 := by
  simp [clockAdjusted,hP,outerPotential]

/-- Arithmetic consumer of the generic trajectory with phase16 gap r-8,
width2*r+10, initial total potential4, and predecessor width2*s+3. -/
theorem clock_return_arithmetic (r s : Nat) (hr : 8≤r)
    (h : 183*(2*(r-8))+850*(2*r+10)≤4+850*(2*s+3)) :
    1033*r+1509≤850*s := by omega

#print axioms actual_outer_clock_step
#print axioms outer_two_first_of_equal_inner_carry
#print axioms outer_two_clock_step
#print axioms strict_clock_combination
#print axioms strict_budget_to_clock_budget
#print axioms clock_adjusted_initial
#print axioms clock_return_arithmetic
end X07AdaptiveZeros.FrontFourClock
