import P196.OriginalMotifMinimumGrowthClock

open DecimalDigits FoldedDecimal OverflowCarryNormalization DecimalWidthGrowth
open P196.Agent4.WholeWord P196.OriginalMotifMinimumGrowthClock
set_option autoImplicit false
set_option Elab.async false

example : ∀ (a b : Nat),
    Nat × Nat :=
  @P196.OriginalMotifMinimumGrowthClock.HeadStep

#print axioms P196.OriginalMotifMinimumGrowthClock.HeadStep

example : ∀ (a b g : Nat → Nat) (p : Nat) (hp : 0<p)
    (ha : ∀ i, i<p → 0<a i ∧ a i≤18)
    (hb : ∀ i, i<p → b i≤1)
    (hs : ∀ i, i<p → HeadStep (a i) (b i)=(a (i+1),g i))
    (ht : ∀ i, i<p →
      lowerPotential (a (i+1))+1=lowerPotential (a i)+4*g i)
    (hc : a p=a 0),
    ∀ i, i<p →
      (a i=1 ∧ a ((i+1)%p)=2 ∧ g i=0) ∨
      (a i=2 ∧ a ((i+1)%p)=5 ∧ g i=0) ∨
      (a i=5 ∧ a ((i+1)%p)=10 ∧ g i=0) ∨
      (a i=10 ∧ a ((i+1)%p)=1 ∧ g i=1) :=
  @P196.OriginalMotifMinimumGrowthClock.tight_closed_head_cycle

#print axioms P196.OriginalMotifMinimumGrowthClock.tight_closed_head_cycle

example : ∀ (q : Nat → Nat) (L p : Nat) (hp : 0<p)
    (ha : Admissible L q)
    (hr : (iterPairs q L p).2 0=q 0)
    (hw : p+4*L=4*(iterPairs q L p).1),
    let a :=
  @P196.OriginalMotifMinimumGrowthClock.actual_minimum_width_head_cycle

#print axioms P196.OriginalMotifMinimumGrowthClock.actual_minimum_width_head_cycle

