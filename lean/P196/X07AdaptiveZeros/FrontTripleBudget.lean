import P196.X07AdaptiveZeros.FrontTripleActual
import P196.X07AdaptiveZeros.FrontTripleSingleton
import P196.X07AdaptiveZeros.FrontPairJoint
import P196.X07AdaptiveZeros.Trajectory

/-! An abstract natural-valued three-cell budget with weight three and
overflow allowance seven. Every port used by the physical application is
a carry computed from the same complete source word. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry
open OverflowCarryNormalization CarryHistory

def FrontTripleBudget (H : Nat → Nat → Nat → Nat → Nat) : Prop :=
  ∀ o p f t d u : Nat, 0<o → o≤18 → p≤18 → f≤18 → t≤18 → d≤1 → u≤1 →
    3*frontPairErosion (frontPairOuterCarry o d) p f ((t+u)/10) +
      H (frontPairOuterNext o d)
        (frontTripleStep (frontPairOuterCarry o d) p f t u).1
        (frontTripleStep (frontPairOuterCarry o d) p f t u).2.1
        (frontTripleStep (frontPairOuterCarry o d) p f t u).2.2 ≤
      H o p f t + 7*frontPairOuterCarry o d

def frontTripleBoundaryPotential (H : Nat → Nat → Nat → Nat → Nat)
    (q : Nat → Nat) (p : Nat×Nat) : Nat :=
  H (q 0) (q (p.1-1)) (q (p.1-2)) (q (p.1-3)) +
    H (q 0) (q p.2) (q (p.2+1)) (q (p.2+2))

private theorem actual_outer_triple_budget (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) :
    nextColumns q L 0=frontPairOuterNext (q 0) (carry q (L-1)) := by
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

private theorem left_triple_entry (q : Nat → Nat) (lo : Nat) (hlo : 3≤lo) :
    (q (lo-1)+(q (lo-2)+(q (lo-3)+carry q (lo-3))/10)/10)/10=carry q lo := by
  have he : carry q (lo-2)=(q (lo-3)+carry q (lo-3))/10 := by
    rw [carry_pred q (lo-2) (by omega),show lo-2-1=lo-3 by omega]
  have hc : carry q (lo-1)=(q (lo-2)+carry q (lo-2))/10 := by
    rw [carry_pred q (lo-1) (by omega),show lo-1-1=lo-2 by omega]
  rw [←he,←hc,←carry_pred q lo (by omega)]

private theorem right_triple_entry (q : Nat → Nat) (L hi : Nat)
    (ha : Admissible L q) (hhi : hi+2<L) :
    (q hi+(q (hi+1)+(q (hi+2)+carry q (L-hi-3))/10)/10)/10=carry q (L-hi) := by
  have he : carry q (L-hi-2)=(q (hi+2)+carry q (L-hi-3))/10 := by
    have hh := right_entry_carry q L (hi+2) ha hhi
    simpa only [show L-(hi+2)=L-hi-2 by omega,
      show L-hi-2-1=L-hi-3 by omega] using hh
  have hc : carry q (L-hi-1)=(q (hi+1)+carry q (L-hi-2))/10 := by
    have hh := right_entry_carry q L (hi+1) ha (by omega)
    simpa only [show L-(hi+1)=L-hi-1 by omega,
      show L-hi-1-1=L-hi-2 by omega] using hh
  rw [←he,←hc,←right_entry_carry q L hi ha (by omega)]

private theorem front_triple_boundary_step_of_maps
    (H : Nat → Nat → Nat → Nat → Nat) (hbudget : FrontTripleBudget H)
    (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 3≤lo) (hhi : hi+2<L) (hpos : lo<hi)
    (hmapLeft :
      (nextColumns q L ((gapStep q L (lo,hi)).1-1),
        nextColumns q L ((gapStep q L (lo,hi)).1-2),
        nextColumns q L ((gapStep q L (lo,hi)).1-3)) =
      frontTripleStep (carry q L) (q (lo-1)) (q (lo-2))
        (q (lo-3)) (carry q (lo-3)))
    (hmapRight :
      (nextColumns q L (gapStep q L (lo,hi)).2,
        nextColumns q L ((gapStep q L (lo,hi)).2+1),
        nextColumns q L ((gapStep q L (lo,hi)).2+2)) =
      frontTripleStep (carry q L) (q hi) (q (hi+1))
        (q (hi+2)) (carry q (L-hi-3))) :
    3*(2*(1-carry q L)*carry q lo+carry q L) +
      3*(2*(1-carry q L)*carry q (L-hi)+carry q L) +
      frontTripleBoundaryPotential H (nextColumns q L) (gapStep q L (lo,hi)) ≤
      frontTripleBoundaryPotential H q (lo,hi)+14*carry q L := by
  have hg : frontPairOuterCarry (q 0) (carry q (L-1))=carry q L :=
    (carry_top q L ha).symm
  have houter := actual_outer_triple_budget q L ha
  have hd := carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hleft := hbudget (q 0) (q (lo-1)) (q (lo-2)) (q (lo-3))
    (carry q (L-1)) (carry q (lo-3)) ha.2.1 (ha.2.2.1 0 ha.1)
    (ha.2.2.1 (lo-1) (by omega)) (ha.2.2.1 (lo-2) (by omega))
    (ha.2.2.1 (lo-3) (by omega)) hd
    (carry_bounded q L ha.2.2.1 (lo-3) (by omega))
  have hright := hbudget (q 0) (q hi) (q (hi+1)) (q (hi+2))
    (carry q (L-1)) (carry q (L-hi-3)) ha.2.1 (ha.2.2.1 0 ha.1)
    (ha.2.2.1 hi (by omega)) (ha.2.2.1 (hi+1) (by omega))
    (ha.2.2.1 (hi+2) hhi) hd
    (carry_bounded q L ha.2.2.1 (L-hi-3) (by omega))
  rw [hg,←houter] at hleft hright
  rw [←hmapLeft] at hleft
  rw [←hmapRight] at hright
  dsimp only at hleft hright
  rw [frontPairErosion,left_triple_entry q lo hlo] at hleft
  rw [frontPairErosion,right_triple_entry q L hi ha hhi] at hright
  dsimp only [frontTripleBoundaryPotential]
  omega

theorem front_triple_budget_step (H : Nat → Nat → Nat → Nat → Nat)
    (hbudget : FrontTripleBudget H) (q : Nat → Nat) (L : Nat) (p : Nat×Nat)
    (ha : Admissible L q) (hlo : 3≤p.1) (hhi : p.2+2<L)
    (hspan : p.1+2≤p.2) (hr : Band q p.1 p.2 0) :
    6*(p.2-p.1)+frontTripleBoundaryPotential H (nextColumns q L) (gapStep q L p) ≤
      6*((gapStep q L p).2-(gapStep q L p).1)+
        frontTripleBoundaryPotential H q p+14*carry q L := by
  rcases p with ⟨lo,hi⟩
  dsimp only at hlo hhi hspan hr ⊢
  have hcharge := front_triple_boundary_step_of_maps H hbudget q L lo hi
    ha hlo hhi (by omega)
    (left_front_triple_transition q L lo hi ha hlo hhi hspan hr)
    (right_front_triple_transition q L lo hi ha hlo hhi hspan hr)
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
  omega

theorem front_triple_budget_zero_entry (H : Nat → Nat → Nat → Nat → Nat)
    (hbudget : FrontTripleBudget H) (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 3≤lo) (hhi : hi+2<L)
    (hpos : lo<hi) (hr : Band q lo hi 0)
    (hg : carry q L=0) (ha0 : carry q lo=0) (hb0 : carry q (L-hi)=0) :
    frontTripleBoundaryPotential H (nextColumns q L) (gapStep q L (lo,hi)) ≤
      frontTripleBoundaryPotential H q (lo,hi) := by
  have h := front_triple_boundary_step_of_maps H hbudget q L lo hi
    ha hlo hhi hpos
    (left_front_triple_zero_entry q L lo hi ha hlo hhi hpos hr hg ha0)
    (right_front_triple_zero_entry q L lo hi ha hlo hhi hpos hr hg hb0)
  simpa only [hg,ha0,hb0,Nat.sub_zero,Nat.mul_zero,Nat.add_zero,Nat.zero_add] using h

/-- A consuming nongrowth source already pays six from any natural-valued
finite budget. This uses only a pure successor's nonnegative potential,
and does not require an actual erasing-singleton successor formula. -/
theorem front_triple_budget_consuming_potential
    (H : Nat → Nat → Nat → Nat → Nat) (hbudget : FrontTripleBudget H)
    (o p f t u : Nat) (ho : 0<o) (ho9 : o≤9)
    (hp : p≤18) (hf : f≤18) (ht : t≤18) (hu : u≤1)
    (hentry : (p+(f+(t+u)/10)/10)/10=1) :
    6≤H o p f t := by
  have h := hbudget o p f t 0 u ho (by omega) hp hf ht (by decide) hu
  have hg : frontPairOuterCarry o 0=0 := by unfold frontPairOuterCarry; omega
  have he : frontPairErosion 0 p f ((t+u)/10)=2 := by
    simp [frontPairErosion,hentry]
  rw [hg,he] at h
  omega

theorem front_triple_left_consuming_bound
    (H : Nat → Nat → Nat → Nat → Nat) (hbudget : FrontTripleBudget H)
    (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 3≤lo) (hhi : hi+2<L) (hpos : lo<hi)
    (hg : carry q L=0) (hentry : carry q lo=1) :
    6≤frontTripleBoundaryPotential H q (lo,hi) := by
  have htop := carry_top q L ha
  have ho9 : q 0≤9 := by omega
  have hb := front_triple_budget_consuming_potential H hbudget
    (q 0) (q (lo-1)) (q (lo-2)) (q (lo-3)) (carry q (lo-3)) ha.2.1 ho9
    (ha.2.2.1 (lo-1) (by omega)) (ha.2.2.1 (lo-2) (by omega))
    (ha.2.2.1 (lo-3) (by omega))
    (carry_bounded q L ha.2.2.1 (lo-3) (by omega))
    (by rw [left_triple_entry q lo hlo]; exact hentry)
  dsimp only [frontTripleBoundaryPotential]
  omega

theorem front_triple_right_consuming_bound
    (H : Nat → Nat → Nat → Nat → Nat) (hbudget : FrontTripleBudget H)
    (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 3≤lo) (hhi : hi+2<L) (hpos : lo<hi)
    (hg : carry q L=0) (hentry : carry q (L-hi)=1) :
    6≤frontTripleBoundaryPotential H q (lo,hi) := by
  have htop := carry_top q L ha
  have ho9 : q 0≤9 := by omega
  have hb := front_triple_budget_consuming_potential H hbudget
    (q 0) (q hi) (q (hi+1)) (q (hi+2)) (carry q (L-hi-3)) ha.2.1 ho9
    (ha.2.2.1 hi (by omega)) (ha.2.2.1 (hi+1) (by omega))
    (ha.2.2.1 (hi+2) hhi)
    (carry_bounded q L ha.2.2.1 (L-hi-3) (by omega))
    (by rw [right_triple_entry q L hi ha hhi]; exact hentry)
  dsimp only [frontTripleBoundaryPotential]
  omega

#print axioms front_triple_budget_step
#print axioms front_triple_budget_zero_entry
#print axioms front_triple_budget_consuming_potential
#print axioms front_triple_left_consuming_bound
#print axioms front_triple_right_consuming_bound
end X07AdaptiveZeros
