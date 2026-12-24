import P196.X07AdaptiveZeros.FrontFourActual
import P196.X07AdaptiveZeros.FrontFourSingleton
import P196.X07AdaptiveZeros.FrontPairJoint

/-! A finite natural-valued budget retaining two outer coefficients and
four coefficients behind one zero front. The potential argument order is
`a,b,p,f,t,v`. The intended rank instance is
`2 * (61 * frontTripleWidthPotential a p f t +
  CoupledRank.globalRank a p f t b v)`; that instance is a separate proof
obligation and is not assumed to have been certified here.

The physical normalization maps are reused from FrontFourActual and
FrontFourSingleton. The erasure accounting and consuming-source argument
extend the established FrontTripleBudget mechanism to this larger state
and to arbitrary natural weights. Every port supplied below is a carry
of the same complete source word. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry

def FrontFourBudget (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ a b p f t v e u : Nat,
    0<a → a≤18 → b≤18 → p≤18 → f≤18 → t≤18 → v≤18 → e≤1 → u≤1 →
    let g := outerTwoCarry a b e
    let z := outerTwoNext a b e
    let zf := FrontFourCycle.frontFourStep g p f t v u
    weight * frontPairErosion g p f ((t+(v+u)/10)/10) +
      F z.1 z.2 zf.1 zf.2.1 zf.2.2.1 zf.2.2.2 ≤
      F a b p f t v + allowance*g

def frontFourBoundaryPotential (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (q : Nat → Nat) (p : Nat×Nat) : Nat :=
  F (q 0) (q 1) (q (p.1-1)) (q (p.1-2)) (q (p.1-3)) (q (p.1-4)) +
    F (q 0) (q 1) (q p.2) (q (p.2+1)) (q (p.2+2)) (q (p.2+3))

private theorem left_four_budget_data (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (hbudget : FrontFourBudget weight allowance F)
    (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 4≤lo) (hhi : hi+3<L) (hpos : lo<hi) :
    let z := FrontFourCycle.frontFourStep (carry q L)
      (q (lo-1)) (q (lo-2)) (q (lo-3)) (q (lo-4)) (carry q (lo-4))
    weight*(2*(1-carry q L)*carry q lo+carry q L) +
      F (nextColumns q L 0) (nextColumns q L 1) z.1 z.2.1 z.2.2.1 z.2.2.2 ≤
      F (q 0) (q 1) (q (lo-1)) (q (lo-2)) (q (lo-3)) (q (lo-4)) +
        allowance*carry q L := by
  obtain ⟨ho,hg⟩ := outer_two_actual_transition q L ha (by omega)
  have h := hbudget (q 0) (q 1) (q (lo-1)) (q (lo-2)) (q (lo-3)) (q (lo-4))
    (carry q (L-2)) (carry q (lo-4)) ha.2.1 (ha.2.2.1 0 ha.1)
    (ha.2.2.1 1 (by omega))
    (ha.2.2.1 (lo-1) (by omega)) (ha.2.2.1 (lo-2) (by omega))
    (ha.2.2.1 (lo-3) (by omega)) (ha.2.2.1 (lo-4) (by omega))
    (carry_bounded q L ha.2.2.1 (L-2) (by omega))
    (carry_bounded q L ha.2.2.1 (lo-4) (by omega))
  dsimp only at h ⊢
  rw [ho,hg,frontPairErosion,left_front_four_entry q lo hlo] at h
  exact h

private theorem right_four_budget_data (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (hbudget : FrontFourBudget weight allowance F)
    (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 4≤lo) (hhi : hi+3<L) (hpos : lo<hi) :
    let z := FrontFourCycle.frontFourStep (carry q L)
      (q hi) (q (hi+1)) (q (hi+2)) (q (hi+3)) (carry q (L-hi-4))
    weight*(2*(1-carry q L)*carry q (L-hi)+carry q L) +
      F (nextColumns q L 0) (nextColumns q L 1) z.1 z.2.1 z.2.2.1 z.2.2.2 ≤
      F (q 0) (q 1) (q hi) (q (hi+1)) (q (hi+2)) (q (hi+3)) +
        allowance*carry q L := by
  obtain ⟨ho,hg⟩ := outer_two_actual_transition q L ha (by omega)
  have h := hbudget (q 0) (q 1) (q hi) (q (hi+1)) (q (hi+2)) (q (hi+3))
    (carry q (L-2)) (carry q (L-hi-4)) ha.2.1 (ha.2.2.1 0 ha.1)
    (ha.2.2.1 1 (by omega)) (ha.2.2.1 hi (by omega))
    (ha.2.2.1 (hi+1) (by omega)) (ha.2.2.1 (hi+2) (by omega))
    (ha.2.2.1 (hi+3) hhi)
    (carry_bounded q L ha.2.2.1 (L-2) (by omega))
    (carry_bounded q L ha.2.2.1 (L-hi-4) (by omega))
  dsimp only at h ⊢
  rw [ho,hg,frontPairErosion,right_front_four_entry q L hi ha hhi] at h
  exact h

private theorem front_four_boundary_step_of_maps (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (hbudget : FrontFourBudget weight allowance F)
    (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 4≤lo) (hhi : hi+3<L) (hpos : lo<hi)
    (hmapLeft :
      (nextColumns q L ((gapStep q L (lo,hi)).1-1),
        nextColumns q L ((gapStep q L (lo,hi)).1-2),
        nextColumns q L ((gapStep q L (lo,hi)).1-3),
        nextColumns q L ((gapStep q L (lo,hi)).1-4)) =
      FrontFourCycle.frontFourStep (carry q L) (q (lo-1)) (q (lo-2))
        (q (lo-3)) (q (lo-4)) (carry q (lo-4)))
    (hmapRight :
      (nextColumns q L (gapStep q L (lo,hi)).2,
        nextColumns q L ((gapStep q L (lo,hi)).2+1),
        nextColumns q L ((gapStep q L (lo,hi)).2+2),
        nextColumns q L ((gapStep q L (lo,hi)).2+3)) =
      FrontFourCycle.frontFourStep (carry q L) (q hi) (q (hi+1))
        (q (hi+2)) (q (hi+3)) (carry q (L-hi-4))) :
    weight*(2*(1-carry q L)*carry q lo+carry q L) +
      weight*(2*(1-carry q L)*carry q (L-hi)+carry q L) +
      frontFourBoundaryPotential F (nextColumns q L) (gapStep q L (lo,hi)) ≤
      frontFourBoundaryPotential F q (lo,hi)+(allowance+allowance)*carry q L := by
  have hl := left_four_budget_data weight allowance F hbudget q L lo hi ha hlo hhi hpos
  have hr := right_four_budget_data weight allowance F hbudget q L lo hi ha hlo hhi hpos
  dsimp only at hl hr
  rw [←hmapLeft] at hl
  rw [←hmapRight] at hr
  dsimp only at hl hr
  dsimp only [frontFourBoundaryPotential]
  rw [Nat.add_mul]
  omega

/-- Both finite boundary charges account for twice the actual loss of a
source span of at least two. An empty descendant is permitted. -/
theorem front_four_budget_step (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (hbudget : FrontFourBudget weight allowance F)
    (q : Nat → Nat) (L : Nat) (p : Nat×Nat)
    (ha : Admissible L q) (hlo : 4≤p.1) (hhi : p.2+3<L)
    (hspan : p.1+2≤p.2) (hr : Band q p.1 p.2 0) :
    weight*(2*(p.2-p.1)) +
      frontFourBoundaryPotential F (nextColumns q L) (gapStep q L p) ≤
      weight*(2*((gapStep q L p).2-(gapStep q L p).1)) +
        frontFourBoundaryPotential F q p+(allowance+allowance)*carry q L := by
  rcases p with ⟨lo,hi⟩
  dsimp only at hlo hhi hspan hr ⊢
  have hcharge := front_four_boundary_step_of_maps weight allowance F hbudget
    q L lo hi ha hlo hhi (by omega)
    (left_front_four_transition q L lo hi ha hlo hhi hspan hr)
    (right_front_four_transition q L lo hi ha hlo hhi hspan hr)
  have hleftBit := carry_bounded q L ha.2.2.1 lo (by omega)
  have hrightBit := carry_bounded q L ha.2.2.1 (L-hi) (by omega)
  have hgBit := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
  have hcost :
      (2*(1-carry q L)*carry q lo+carry q L) +
        (2*(1-carry q L)*carry q (L-hi)+carry q L) +
        2*((gapStep q L (lo,hi)).2-(gapStep q L (lo,hi)).1)=2*(hi-lo) := by
    by_cases hg0 : carry q L=0
    · simp only [gapStep,hg0,if_true,Prod.fst,Prod.snd,Nat.sub_zero,
        Nat.mul_one,Nat.add_zero]
      omega
    · have hg1 : carry q L=1 := by omega
      simp only [gapStep,hg1,if_neg (by decide : (1 : Nat)≠0),Prod.fst,Prod.snd,
        Nat.sub_self,Nat.mul_zero,Nat.zero_mul,Nat.zero_add]
      omega
  have hweighted := congrArg (fun n : Nat => weight*n) hcost
  simp only [Nat.mul_add] at hcharge hweighted
  omega

/-- A surviving singleton uses only the zero-entry normalization maps. -/
theorem front_four_budget_zero_entry (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (hbudget : FrontFourBudget weight allowance F)
    (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 4≤lo) (hhi : hi+3<L)
    (hpos : lo<hi) (hr : Band q lo hi 0)
    (hg : carry q L=0) (ha0 : carry q lo=0) (hb0 : carry q (L-hi)=0) :
    frontFourBoundaryPotential F (nextColumns q L) (gapStep q L (lo,hi)) ≤
      frontFourBoundaryPotential F q (lo,hi) := by
  have h := front_four_boundary_step_of_maps weight allowance F hbudget
    q L lo hi ha hlo hhi hpos
    (left_front_four_zero_entry q L lo hi ha hlo hhi hpos hr hg ha0)
    (right_front_four_zero_entry q L lo hi ha hlo hhi hpos hr hg hb0)
  simpa only [hg,ha0,hb0,Nat.sub_zero,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using h

/-- A consuming source pays two weights from the finite inequality alone.
The pure successor potential is merely nonnegative; its four-tuple need
not describe the physical successor of a consumed singleton. -/
theorem front_four_left_consuming_bound (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (hbudget : FrontFourBudget weight allowance F)
    (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 4≤lo) (hhi : hi+3<L) (hpos : lo<hi)
    (hg : carry q L=0) (hentry : carry q lo=1) :
    weight*2≤frontFourBoundaryPotential F q (lo,hi) := by
  have h := left_four_budget_data weight allowance F hbudget q L lo hi ha hlo hhi hpos
  dsimp only at h
  simp only [hg,hentry,Nat.sub_zero,Nat.mul_one,Nat.add_zero,Nat.mul_zero] at h
  dsimp only [frontFourBoundaryPotential]
  omega

theorem front_four_right_consuming_bound (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (hbudget : FrontFourBudget weight allowance F)
    (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 4≤lo) (hhi : hi+3<L) (hpos : lo<hi)
    (hg : carry q L=0) (hentry : carry q (L-hi)=1) :
    weight*2≤frontFourBoundaryPotential F q (lo,hi) := by
  have h := right_four_budget_data weight allowance F hbudget q L lo hi ha hlo hhi hpos
  dsimp only at h
  simp only [hg,hentry,Nat.sub_zero,Nat.mul_one,Nat.add_zero,Nat.mul_zero] at h
  dsimp only [frontFourBoundaryPotential]
  omega

/-- Overflow consumption is paid by the two pure source inequalities.
This removes the need for a separate weight-versus-allowance assumption. -/
theorem front_four_overflow_consuming_bound (weight allowance : Nat)
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (hbudget : FrontFourBudget weight allowance F)
    (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 4≤lo) (hhi : hi+3<L) (hpos : lo<hi)
    (hg : carry q L=1) :
    weight*2≤frontFourBoundaryPotential F q (lo,hi)+(allowance+allowance) := by
  have hl := left_four_budget_data weight allowance F hbudget q L lo hi ha hlo hhi hpos
  have hr := right_four_budget_data weight allowance F hbudget q L lo hi ha hlo hhi hpos
  dsimp only at hl hr
  simp only [hg,Nat.sub_self,Nat.mul_zero,Nat.zero_mul,Nat.zero_add,Nat.mul_one] at hl hr
  dsimp only [frontFourBoundaryPotential]
  omega

#print axioms front_four_budget_step
#print axioms front_four_budget_zero_entry
#print axioms front_four_left_consuming_bound
#print axioms front_four_right_consuming_bound
#print axioms front_four_overflow_consuming_bound
end X07AdaptiveZeros
