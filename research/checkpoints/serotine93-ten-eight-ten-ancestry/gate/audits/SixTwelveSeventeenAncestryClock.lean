import P196.Actual196NongrowthAdjacency.SixTwelveSeventeenAncestryClock
/-! Complete intended-type audit. Native verification is pending. -/
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
#check (P196.Actual196NongrowthAdjacency.SixTwelveSeventeenAncestryClock.numeric_positive_time_two_step_clock :
  ∀ (n t : Nat) (_hn : 0 < n) (_ht : 1 ≤ t)
    (d : Nat → Nat) (L : Nat) (_hd : Canonical (orbit n t) d L),
    let q := columnSum d L
    let W := nextWidth q L
    let r := nextColumns q L
    let N := nextWidth r W
    let s := nextColumns r W
    3 ≤ N → s 0 = 6 → (s 1 = 12 ∨ s 1 = 17) →
      ((carry q L = 1 ∧ carry r W = 0) ∨
       (carry q L = 0 ∧ carry r W = 1)) ∧
      (s 1 = 17 → carry r W = 0 ∧ carry q L = 1))
#print axioms P196.Actual196NongrowthAdjacency.SixTwelveSeventeenAncestryClock.numeric_positive_time_two_step_clock
