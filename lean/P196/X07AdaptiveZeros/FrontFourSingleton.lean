import P196.X07AdaptiveZeros.FrontFourActual
import P196.X07AdaptiveZeros.FrontTripleSingleton

/-! Four-column maps for a positive zero band with zero entry carry.
The accepted three-column singleton maps provide the first three outputs.
The fourth-coordinate formulas already hold for every positive source
span, so they require no additional singleton calculation. These maps
cover a surviving singleton; a consumed singleton is handled by dropping
the descendant live potential and charging its source potential. -/

namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal PaperBandBudgets RunAncestry

theorem left_front_four_zero_entry (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 4≤lo) (hhi : hi+3<L)
    (hpos : lo<hi) (hr : Band q lo hi 0)
    (hg : carry q L=0) (ha0 : carry q lo=0) :
    (nextColumns q L ((gapStep q L (lo,hi)).1-1),
      nextColumns q L ((gapStep q L (lo,hi)).1-2),
      nextColumns q L ((gapStep q L (lo,hi)).1-3),
      nextColumns q L ((gapStep q L (lo,hi)).1-4)) =
      FrontFourCycle.frontFourStep (carry q L) (q (lo-1)) (q (lo-2))
        (q (lo-3)) (q (lo-4)) (carry q (lo-4)) := by
  have hv : carry q (lo-3)=(q (lo-4)+carry q (lo-4))/10 := by
    rw [carry_pred q (lo-3) (by omega),show lo-3-1=lo-4 by omega]
  have ht := left_front_triple_zero_entry q L lo hi ha
    (by omega) (by omega) hpos hr hg ha0
  have hf := left_front_fourth_transition q L lo hi ha hlo hhi hpos hr
  dsimp only [FrontFourCycle.frontFourStep]
  rw [←hv]
  exact Prod.ext (congrArg (fun z : Nat×Nat×Nat => z.1) ht)
    (Prod.ext (congrArg (fun z : Nat×Nat×Nat => z.2.1) ht)
      (Prod.ext (congrArg (fun z : Nat×Nat×Nat => z.2.2) ht) hf))

theorem right_front_four_zero_entry (q : Nat → Nat) (L lo hi : Nat)
    (ha : Admissible L q) (hlo : 4≤lo) (hhi : hi+3<L)
    (hpos : lo<hi) (hr : Band q lo hi 0)
    (hg : carry q L=0) (hb0 : carry q (L-hi)=0) :
    (nextColumns q L (gapStep q L (lo,hi)).2,
      nextColumns q L ((gapStep q L (lo,hi)).2+1),
      nextColumns q L ((gapStep q L (lo,hi)).2+2),
      nextColumns q L ((gapStep q L (lo,hi)).2+3)) =
      FrontFourCycle.frontFourStep (carry q L) (q hi) (q (hi+1))
        (q (hi+2)) (q (hi+3)) (carry q (L-hi-4)) := by
  have hv : carry q (L-hi-3)=(q (hi+3)+carry q (L-hi-4))/10 := by
    have hh := right_entry_carry q L (hi+3) ha hhi
    simpa only [show L-(hi+3)=L-hi-3 by omega,
      show L-hi-3-1=L-hi-4 by omega] using hh
  have ht := right_front_triple_zero_entry q L lo hi ha
    (by omega) (by omega) hpos hr hg hb0
  have hf := right_front_fourth_transition q L lo hi ha hlo hhi hpos hr
  dsimp only [FrontFourCycle.frontFourStep]
  rw [←hv]
  exact Prod.ext (congrArg (fun z : Nat×Nat×Nat => z.1) ht)
    (Prod.ext (congrArg (fun z : Nat×Nat×Nat => z.2.1) ht)
      (Prod.ext (congrArg (fun z : Nat×Nat×Nat => z.2.2) ht) hf))

#print axioms left_front_four_zero_entry
#print axioms right_front_four_zero_entry
end X07AdaptiveZeros
