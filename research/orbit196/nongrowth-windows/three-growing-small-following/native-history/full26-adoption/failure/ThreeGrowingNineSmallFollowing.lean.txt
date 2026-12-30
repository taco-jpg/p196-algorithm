import P196.Foundations.LychrelDigitSums

/-!
SOURCE_ONLY_UNCOMPILED. Three SAME growing rows at adjacent columns with F-current9,D-current9,D-next at most1 force F-next0/1/9 and retain exact correlated A/E/D/back ports. This supplies the next high17 F11 obligation after the matched F10=9 join. All26 original point inputs are explicit; no global P196 assertion.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing

private theorem back_bit (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) : backCarry q L i ≤ 1 :=
  carry_bounded q L ha.2.2.1 (L - i) (Nat.sub_le _ _)

private theorem growing_balance (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi0 : 0 < i) (hi : i < L)
    (hGrow : carry q L = 1) :
    nextColumns q L i + 10 * (carry q (i + 1) + backCarry q L (i - 1)) =
      q i + q (i - 1) + carry q i + backCarry q L i := by
  have he := next_column_overflow_interior q L i hi0 hi ha.2.2.2.1 hGrow
  have hind : L - i + 1 = L - (i - 1) := by omega
  rw [hind] at he
  exact he

private theorem column_constraints (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hi : i<L) :
    q i≤18 ∧ carry q i≤1 ∧ carry q (i+1)≤1 ∧
    backCarry q L i≤1 ∧ backCarry q L (i+1)≤1 ∧
    10*carry q (i+1)≤q i+carry q i ∧
    q i+carry q i≤10*carry q (i+1)+9 ∧
    10*backCarry q L i≤q i+backCarry q L (i+1) ∧
    q i+backCarry q L (i+1)≤10*backCarry q L i+9 := by
  have hBound := ha.2.2.1 i hi
  have hLow := carry_bounded q L ha.2.2.1 i (by omega)
  have hLowNext := carry_bounded q L ha.2.2.1 (i+1) (by omega)
  have hBack := back_bit q L i ha
  have hBackNext := back_bit q L (i+1) ha
  have hLEq := column_equation q i
  have hLBound := output_bounded q i
  have hBEq := back_column_equation q L i ha.2.2.2.1 hi
  have hBBound : backOutput q L i≤9 := output_bounded q (L-1-i)
  omega

theorem three_growing_nine_small_following
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a)
    (he : Admissible (L+2) e) (hi : 0<i) (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : ∀ r, r<L → nextColumns f L r=a r)
    (hAE : ∀ r, r<L+1 → nextColumns a (L+1) r=e r)
    (hED : ∀ r, r<L+2 → nextColumns e (L+2) r=d r)
    (hFPrev : f (i-1)=0) (hAPrev : a (i-1)=0) (hEPrev : e (i-1)=8)
    (hFLow : carry f i=0) (hALow : carry a i=0) (hELow : carry e i=0)
    (hFi : f i=9) (hDi : d i=9) (hSmall : d (i+1)≤1) :
    (f (i+1)=0 ∨ f (i+1)=1 ∨ f (i+1)=9) ∧
    (f (i+1)=0 →
      a i=9 ∧ e i=10 ∧ a (i+1)=9 ∧ e (i+1)=9 ∧
      d (i+1)=backCarry e (L+2) (i+1) ∧
      backCarry f L i=0 ∧ backCarry a (L+1) i=1 ∧
      backCarry a (L+1) (i+1)=1) ∧
    (f (i+1)=1 →
      a i=9 ∧ e i=10 ∧ a (i+1)=10 ∧ e (i+1)=0 ∧ d (i+1)=1 ∧
      backCarry f L i=0 ∧ backCarry a (L+1) i=1 ∧
      backCarry a (L+1) (i+1)=1) ∧
    (f (i+1)=9 →
      a i=10 ∧ e i=1 ∧ a (i+1)=9 ∧ e (i+1)=0 ∧ d (i+1)=1 ∧
      backCarry f L i=1 ∧ backCarry a (L+1) i=1 ∧
      backCarry a (L+1) (i+1)=0) := by
  have hPred : i-1+1=i := by omega
  have hSuccPred : (i+1)-1=i := by omega
  have hFPrevBounds := column_constraints f L (i-1) hf (by omega)
  rw [hPred] at hFPrevBounds
  have hFI := column_constraints f L i hf (by omega)
  have hFNext := column_constraints f L (i+1) hf (by omega)
  change f (i+1)≤18 ∧ carry f (i+1)≤1 ∧ carry f (i+2)≤1 ∧
    backCarry f L (i+1)≤1 ∧ backCarry f L (i+2)≤1 ∧
    10*carry f (i+2)≤f (i+1)+carry f (i+1) ∧
    f (i+1)+carry f (i+1)≤10*carry f (i+2)+9 ∧
    10*backCarry f L (i+1)≤f (i+1)+backCarry f L (i+2) ∧
    f (i+1)+backCarry f L (i+2)≤10*backCarry f L (i+1)+9 at hFNext
  have hAPrevBounds := column_constraints a (L+1) (i-1) ha (by omega)
  rw [hPred] at hAPrevBounds
  have hAI := column_constraints a (L+1) i ha (by omega)
  have hANext := column_constraints a (L+1) (i+1) ha (by omega)
  change a (i+1)≤18 ∧ carry a (i+1)≤1 ∧ carry a (i+2)≤1 ∧
    backCarry a (L+1) (i+1)≤1 ∧ backCarry a (L+1) (i+2)≤1 ∧
    10*carry a (i+2)≤a (i+1)+carry a (i+1) ∧
    a (i+1)+carry a (i+1)≤10*carry a (i+2)+9 ∧
    10*backCarry a (L+1) (i+1)≤a (i+1)+backCarry a (L+1) (i+2) ∧
    a (i+1)+backCarry a (L+1) (i+2)≤10*backCarry a (L+1) (i+1)+9 at hANext
  have hEPrevBounds := column_constraints e (L+2) (i-1) he (by omega)
  rw [hPred] at hEPrevBounds
  have hEI := column_constraints e (L+2) i he (by omega)
  have hENext := column_constraints e (L+2) (i+1) he (by omega)
  change e (i+1)≤18 ∧ carry e (i+1)≤1 ∧ carry e (i+2)≤1 ∧
    backCarry e (L+2) (i+1)≤1 ∧ backCarry e (L+2) (i+2)≤1 ∧
    10*carry e (i+2)≤e (i+1)+carry e (i+1) ∧
    e (i+1)+carry e (i+1)≤10*carry e (i+2)+9 ∧
    10*backCarry e (L+2) (i+1)≤e (i+1)+backCarry e (L+2) (i+2) ∧
    e (i+1)+backCarry e (L+2) (i+2)≤10*backCarry e (L+2) (i+1)+9 at hENext
  have hFMapI := growing_balance f L i hf hi (by omega) hFG
  rw [hFA i (by omega)] at hFMapI
  have hFMapNext := growing_balance f L (i+1) hf (by omega) (by omega) hFG
  rw [hFA (i+1) (by omega),hSuccPred] at hFMapNext
  change a (i+1)+10*(carry f (i+2)+backCarry f L i)=
    f (i+1)+f i+carry f (i+1)+backCarry f L (i+1) at hFMapNext
  have hAMapI := growing_balance a (L+1) i ha hi (by omega) hAG
  rw [hAE i (by omega)] at hAMapI
  have hAMapNext := growing_balance a (L+1) (i+1) ha (by omega) (by omega) hAG
  rw [hAE (i+1) (by omega),hSuccPred] at hAMapNext
  change e (i+1)+10*(carry a (i+2)+backCarry a (L+1) i)=
    a (i+1)+a i+carry a (i+1)+backCarry a (L+1) (i+1) at hAMapNext
  have hEMapI := growing_balance e (L+2) i he hi (by omega) hEG
  rw [hED i (by omega)] at hEMapI
  have hEMapNext := growing_balance e (L+2) (i+1) he (by omega) (by omega) hEG
  rw [hED (i+1) (by omega),hSuccPred] at hEMapNext
  change d (i+1)+10*(carry e (i+2)+backCarry e (L+2) i)=
    e (i+1)+e i+carry e (i+1)+backCarry e (L+2) (i+1) at hEMapNext
  have hCurrent :
      (a i=9 ∧ e i=10 ∧ backCarry f L i=0 ∧
        backCarry a (L+1) i=1 ∧ backCarry e (L+2) i=1 ∧
        carry f (i+1)=0 ∧ carry a (i+1)=0 ∧ carry e (i+1)=1) ∨
      (a i=10 ∧ e i=1 ∧ backCarry f L i=1 ∧
        backCarry a (L+1) i=1 ∧ backCarry e (L+2) i=0 ∧
        carry f (i+1)=0 ∧ carry a (i+1)=1 ∧ carry e (i+1)=0) := by omega
  have hFollowing : f (i+1)=0 ∨ f (i+1)=1 ∨ f (i+1)=9 := by
    rcases hCurrent with hNine | hTen <;> omega
  refine ⟨hFollowing,?_,?_,?_⟩
  · intro hZero
    rcases hCurrent with hNine | hTen <;> omega
  · intro hOne
    rcases hCurrent with hNine | hTen <;> omega
  · intro hNineFollowing
    rcases hCurrent with hNine | hTen <;> omega


#print axioms three_growing_nine_small_following
end P196.Direct196Nongrowth.ThreeGrowingNineSmallFollowing
