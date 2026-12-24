import P196.X07AdaptiveZeros.FrontPairSingleton
import P196.X07AdaptiveZeros.FrontPairJoint
import P196.X07AdaptiveZeros.Trajectory

/-! Conditional budgets for a signed potential on (outer, near, far).
Each side uses the shared charge E=2*(1-g)*entry+g. The finite potential
certificate is supplied explicitly, and all observed carries are actual. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry
open OverflowCarryNormalization CarryHistory

def FrontPairBudget (w A : Int) (H : Nat → Nat → Nat → Int) : Prop :=
  ∀ o p f d e : Nat, 0 < o → o ≤ 18 → p ≤ 18 → f ≤ 18 → d ≤ 1 → e ≤ 1 →
    w*(frontPairErosion (frontPairOuterCarry o d) p f e : Int) +
        H (frontPairOuterNext o d)
          (frontPairStep (frontPairOuterCarry o d) p f e).1
          (frontPairStep (frontPairOuterCarry o d) p f e).2 ≤
      H o p f + A*(frontPairOuterCarry o d : Int)

def frontPairBoundaryPotential (H : Nat → Nat → Nat → Int)
    (q : Nat → Nat) (p : Nat×Nat) : Int :=
  H (q 0) (q (p.1-1)) (q (p.1-2)) + H (q 0) (q p.2) (q (p.2+1))

def frontPairGapPotential (H : Nat → Nat → Nat → Int)
    (q : Nat → Nat) (L lo hi t : Nat) : Int :=
  frontPairBoundaryPotential H (iterPairs q L t).2 (gapBounds q L lo hi t)

private theorem actual_outer_pair_budget (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) :
    nextColumns q L 0 = frontPairOuterNext (q 0) (carry q (L-1)) := by
  have htop := carry_top q L ha
  unfold frontPairOuterNext frontPairOuterCarry
  rw [←htop]
  by_cases hg : carry q L=0
  · have he := next_no_overflow q L 0 ha hg ha.1
    have hsmall : q 0+carry q (L-1)<10 := by omega
    have hsmall0 : q 0<10 := by omega
    simp only [carry,Nat.add_zero,Nat.sub_zero] at he
    rw [Nat.mod_eq_of_lt hsmall0,Nat.mod_eq_of_lt hsmall] at he
    simp only [hg,if_true]
    omega
  · have hgBit := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
    have hg1 : carry q L=1 := by omega
    simpa only [hg,if_false] using next_overflow_zero q L ha hg1

private theorem front_pair_boundary_step_of_maps
    (w A : Int) (H : Nat → Nat → Nat → Int) (hbudget : FrontPairBudget w A H)
    (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 2 ≤ lo) (hhi : hi+1 < L) (hpos : lo<hi)
    (hmapLeft :
      (nextColumns q L ((gapStep q L (lo,hi)).1-1),
        nextColumns q L ((gapStep q L (lo,hi)).1-2)) =
      frontPairStep (carry q L) (q (lo-1)) (q (lo-2)) (carry q (lo-2)))
    (hmapRight :
      (nextColumns q L (gapStep q L (lo,hi)).2,
        nextColumns q L ((gapStep q L (lo,hi)).2+1)) =
      frontPairStep (carry q L) (q hi) (q (hi+1)) (carry q (L-hi-2))) :
    w*((2*(1-carry q L)*carry q lo+carry q L : Nat) : Int) +
      w*((2*(1-carry q L)*carry q (L-hi)+carry q L : Nat) : Int) +
      frontPairBoundaryPotential H (nextColumns q L) (gapStep q L (lo,hi)) ≤
    frontPairBoundaryPotential H q (lo,hi) + 2*A*(carry q L : Int) := by
  have hg : frontPairOuterCarry (q 0) (carry q (L-1))=carry q L :=
    (carry_top q L ha).symm
  have houter := actual_outer_pair_budget q L ha
  have hd := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hleft := hbudget (q 0) (q (lo-1)) (q (lo-2))
    (carry q (L-1)) (carry q (lo-2)) ha.2.1 (ha.2.2.1 0 ha.1)
    (ha.2.2.1 (lo-1) (by omega)) (ha.2.2.1 (lo-2) (by omega)) hd
    (carry_bounded q L ha.2.2.1 (lo-2) (by omega))
  have hright := hbudget (q 0) (q hi) (q (hi+1))
    (carry q (L-1)) (carry q (L-hi-2)) ha.2.1 (ha.2.2.1 0 ha.1)
    (ha.2.2.1 hi (by omega)) (ha.2.2.1 (hi+1) hhi) hd
    (carry_bounded q L ha.2.2.1 (L-hi-2) (by omega))
  rw [hg,←houter] at hleft hright
  rw [←hmapLeft] at hleft
  rw [←hmapRight] at hright
  dsimp only at hleft hright
  have hcLeft : carry q (lo-1)=(q (lo-2)+carry q (lo-2))/10 := by
    rw [carry_pred q (lo-1) (by omega),show lo-1-1=lo-2 by omega]
  have heLeft := carry_pred q lo (by omega)
  have hcRight : carry q (L-hi-1)=(q (hi+1)+carry q (L-hi-2))/10 := by
    have h := right_entry_carry q L (hi+1) ha hhi
    simpa only [show L-(hi+1)=L-hi-1 by omega,
      show L-hi-1-1=L-hi-2 by omega] using h
  have heRight := right_entry_carry q L hi ha (by omega)
  rw [frontPairErosion,←hcLeft,←heLeft] at hleft
  rw [frontPairErosion,←hcRight,←heRight] at hright
  dsimp only [frontPairBoundaryPotential]
  simp only [Int.mul_assoc]
  omega

theorem front_pair_budget_step (w A : Int) (H : Nat → Nat → Nat → Int)
    (hbudget : FrontPairBudget w A H)
    (q : Nat → Nat) (L : Nat) (p : Nat×Nat)
    (ha : Admissible L q) (hlo : 2 ≤ p.1) (hhi : p.2+1 < L)
    (hspan : p.1+2 ≤ p.2) (hr : Band q p.1 p.2 0) :
    2*w*((p.2-p.1 : Nat) : Int) +
        frontPairBoundaryPotential H (nextColumns q L) (gapStep q L p) ≤
      2*w*(((gapStep q L p).2-(gapStep q L p).1 : Nat) : Int) +
        frontPairBoundaryPotential H q p + 2*A*(carry q L : Int) := by
  rcases p with ⟨lo,hi⟩
  dsimp only at hlo hhi hspan hr ⊢
  have hcharge := front_pair_boundary_step_of_maps w A H hbudget q L lo hi
    ha hlo hhi (by omega)
    (left_front_pair_transition q L lo hi ha hlo (by omega) hspan hr)
    (right_front_pair_transition q L lo hi ha (by omega) hhi hspan hr)
  have hleftBit := carry_bounded q L ha.2.2.1 lo (by omega)
  have hrightBit := carry_bounded q L ha.2.2.1 (L-hi) (by omega)
  have hgBit := carry_bounded q L ha.2.2.1 L (Nat.le_refl _)
  have hcost :
      ((2*(1-carry q L)*carry q lo+carry q L : Nat) : Int) +
        ((2*(1-carry q L)*carry q (L-hi)+carry q L : Nat) : Int) +
        2*(((gapStep q L (lo,hi)).2-(gapStep q L (lo,hi)).1 : Nat) : Int) =
      2*((hi-lo : Nat) : Int) := by
    by_cases hg0 : carry q L=0
    · simp only [gapStep,hg0,if_true,Prod.fst,Prod.snd,Nat.sub_zero,
        Nat.mul_one,Nat.add_zero]
      omega
    · have hg1 : carry q L=1 := by omega
      simp only [gapStep,hg1,if_neg (by decide : (1 : Nat)≠0),Prod.fst,Prod.snd,
        Nat.sub_self,Nat.mul_zero,Nat.zero_mul,Nat.zero_add]
      omega
  have hweighted := congrArg (fun z : Int => w*z) hcost
  simp only [Int.mul_add,←Int.mul_assoc,Int.mul_comm w 2] at hweighted
  simp only [Int.mul_assoc] at hweighted hcharge ⊢
  omega

/-- A positive nongrowth interval with both entry carries zero keeps its
two actual outside-window potentials nonincreasing, including a singleton. -/
theorem front_pair_budget_zero_entry (w A : Int) (H : Nat → Nat → Nat → Int)
    (hbudget : FrontPairBudget w A H)
    (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 2 ≤ lo) (hhi : hi+1 < L)
    (hpos : lo<hi) (hr : Band q lo hi 0)
    (hg : carry q L=0) (ha0 : carry q lo=0) (hb0 : carry q (L-hi)=0) :
    frontPairBoundaryPotential H (nextColumns q L) (gapStep q L (lo,hi)) ≤
      frontPairBoundaryPotential H q (lo,hi) := by
  have h := front_pair_boundary_step_of_maps w A H hbudget q L lo hi
    ha hlo hhi hpos
    (left_front_pair_zero_entry q L lo hi ha hlo (by omega) hpos hr hg ha0)
    (right_front_pair_zero_entry q L lo hi ha (by omega) hhi hpos hr hg hb0)
  simpa only [hg,ha0,hb0,Nat.sub_zero,Nat.mul_zero,Nat.add_zero,
    Int.natCast_zero,Int.mul_zero,Int.zero_add,Int.add_zero] using h

#print axioms front_pair_budget_step
#print axioms front_pair_budget_zero_entry
end X07AdaptiveZeros
