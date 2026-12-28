import P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet

set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.GrowingPreviousNineOneBackInletImportedAudit

theorem audited_previous_nine_zero_low_one_back_excludes_nine
    (q s : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hi0 : 0<i) (hi : i<N)
    (hGrow : carry q N=1)
    (hMap : ∀ j, j<N → nextColumns q N j=s j)
    (hPrevious : q (i-1)=9)
    (hBackPrevious : backCarry q N (i-1)=1)
    (hLow : carry q i=0)
    (hSBack : backCarry s (N+1) i=1) :
    q i≠9  := by
  exact P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_excludes_nine q s N i hq hs hi0 hi hGrow hMap hPrevious hBackPrevious hLow hSBack

#print axioms P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_excludes_nine

theorem audited_previous_nine_zero_low_one_back_impossible
    (q s : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hs : Admissible (N+1) s)
    (hi0 : 0<i) (hi : i<N)
    (hGrow : carry q N=1)
    (hMap : ∀ j, j<N → nextColumns q N j=s j)
    (hPrevious : q (i-1)=9)
    (hBackPrevious : backCarry q N (i-1)=1)
    (hLow : carry q i=0)
    (hSBack : backCarry s (N+1) i=1) :
    False  := by
  exact P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible q s N i hq hs hi0 hi hGrow hMap hPrevious hBackPrevious hLow hSBack

#print axioms P196.Direct196Nongrowth.GrowingPreviousNineOneBackInlet.previous_nine_zero_low_one_back_impossible

end P196.Direct196Nongrowth.GrowingPreviousNineOneBackInletImportedAudit
