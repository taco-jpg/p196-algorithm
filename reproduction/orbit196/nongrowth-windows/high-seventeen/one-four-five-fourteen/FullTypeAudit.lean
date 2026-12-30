import P196.Orbit196.NongrowthWindows.HighSeventeen.OneFourFiveFourteen

set_option autoImplicit false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

example
    (d u r q s v : Nat → Nat) (N i : Nat)
    (hd : Admissible N d) (hu : Admissible N u) (hr : Admissible N r)
    (hq : Admissible N q) (hs : Admissible (N+1) s) (hv : Admissible (N+1) v)
    (hi : 0<i) (hRoom : i+1<N)
    (hDNG : carry d N=0) (hUNG : carry u N=0) (hRNG : carry r N=0)
    (hQG : carry q N=1) (hSNG : carry s (N+1)=0)
    (hDU : ∀ j, j<N → nextColumns d N j=u j)
    (hUR : ∀ j, j<N → nextColumns u N j=r j)
    (hRQ : ∀ j, j<N → nextColumns r N j=q j)
    (hQS : ∀ j, j<N → nextColumns q N j=s j)
    (hSV : ∀ j, j<N+1 → nextColumns s (N+1) j=v j)
    (hQPrev : q (i-1)=15)
    (hLow : carry d i=1 ∧ carry u i=0 ∧ carry r i=0 ∧
      carry q i=1 ∧ carry s i=1 ∧ carry v i=1)
    (hBack : backCarry d N i=1 ∧ backCarry u N i=0 ∧ backCarry r N i=1 ∧
      backCarry s (N+1) i=0 ∧ backCarry v (N+1) i=0)  : s i=9 ∧ v i=9 ∧
    backCarry s (N+1) (i+1)=0 ∧ backCarry v (N+1) (i+1)=0 ∧
    carry d (i+1)=1 ∧ carry u (i+1)=0 ∧ carry r (i+1)=1 ∧
    carry s (i+1)=1 ∧ carry v (i+1)=1 ∧
    ((d i=12 ∧ u i=5 ∧ r i=11 ∧ q i=3 ∧
      backCarry d N (i+1)=0 ∧ backCarry u N (i+1)=1 ∧ backCarry r N (i+1)=1 ∧
      backCarry q N i=0 ∧ carry q (i+1)=0) ∨
     (d i=13 ∧ u i=8 ∧ r i=16 ∧ q i=12 ∧
      backCarry d N (i+1)=1 ∧ backCarry u N (i+1)=0 ∧ backCarry r N (i+1)=0 ∧
      backCarry q N i=1 ∧ carry q (i+1)=1)) := by
  exact P196.Direct196Nongrowth.HighSeventeenOneFourFiveFourteen.after_fifteen_nine_twelve_thirteen d u r q s v N i hd hu hr hq hs hv hi hRoom hDNG hUNG hRNG hQG hSNG hDU hUR hRQ hQS hSV hQPrev hLow hBack

#print axioms P196.Direct196Nongrowth.HighSeventeenOneFourFiveFourteen.after_fifteen_nine_twelve_thirteen

example
    (f a e d : Nat → Nat) (L i : Nat)
    (hf : Admissible L f) (ha : Admissible (L+1) a) (he : Admissible (L+2) e)
    (hRoom : i+1<L)
    (hFG : carry f L=1) (hAG : carry a (L+1)=1) (hEG : carry e (L+2)=1)
    (hFA : nextColumns f L (i+1)=a (i+1))
    (hAE : nextColumns a (L+1) (i+1)=e (i+1))
    (hED : nextColumns e (L+2) (i+1)=d (i+1))
    (hCurrent :
      (f i=5 ∧ backCarry f L i=0 ∧ carry f (i+1)=0) ∨
      (f i=14 ∧ backCarry f L i=1 ∧ carry f (i+1)=1))
    (hAEPrevious : a i=9 ∧ e i=14 ∧
      backCarry a (L+1) i=0 ∧ backCarry e (L+2) i=1)
    (hNextLow : carry a (i+1)=0 ∧ carry e (i+1)=1)  : 9≤d (i+1) ∧ a (i+1)+5=d (i+1) ∧
    4≤a (i+1) ∧ a (i+1)≤9 ∧ e (i+1)=a (i+1)+9 ∧
    backCarry a (L+1) (i+1)=0 ∧ backCarry e (L+2) (i+1)=1 ∧
    carry a (i+2)=0 ∧ carry e (i+2)=1 ∧
    ((d (i+1)=12 ∨ d (i+1)=13) →
      (f (i+1)=2 ∨ f (i+1)=3 ∨ f (i+1)=11 ∨ f (i+1)=12) ∧
      (a (i+1)=7 ∨ a (i+1)=8) ∧
      carry f (i+2)=backCarry f L (i+1)) := by
  exact P196.Direct196Nongrowth.HighSeventeenOneFourFiveFourteen.three_growing_five_fourteen_next_corridor f a e d L i hf ha he hRoom hFG hAG hEG hFA hAE hED hCurrent hAEPrevious hNextLow

#print axioms P196.Direct196Nongrowth.HighSeventeenOneFourFiveFourteen.three_growing_five_fourteen_next_corridor
