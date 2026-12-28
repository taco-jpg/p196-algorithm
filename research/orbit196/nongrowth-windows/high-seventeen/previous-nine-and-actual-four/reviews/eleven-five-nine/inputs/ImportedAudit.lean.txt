import P196.Direct196Nongrowth.ElevenFiveNineRayObstruction

set_option autoImplicit false
set_option Elab.async false
open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
namespace P196.Direct196Nongrowth.ElevenFiveNineRayObstructionImportedAudit

theorem audited_three_growing_eleven_five_nine_zero_back_impossible
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e) (hd : Admissible (N+3) d)
    (hi0 : 0<i) (hi : i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hEG : carry e (N+2)=1)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : ∀ j, j<N+3 → nextColumns e (N+2) j=d j)
    (hPrev : f (i-1)=11 ∧ a (i-1)=5 ∧ e (i-1)=9)
    (hLow : carry f i=1 ∧ carry a i=0 ∧ carry e i=1)
    (hBackPrevious : backCarry f N (i-1)=1 ∧
      backCarry a (N+1) (i-1)=0 ∧ backCarry e (N+2) (i-1)=0)
    (hF : f i=2 ∨ f i=11)
    (hDBack : backCarry d (N+3) i=0) :
    False  := by
  exact P196.Direct196Nongrowth.ElevenFiveNineRayObstruction.three_growing_eleven_five_nine_zero_back_impossible f a e d N i hf ha he hd hi0 hi hFG hAG hEG hFA hAE hED hPrev hLow hBackPrevious hF hDBack

#print axioms P196.Direct196Nongrowth.ElevenFiveNineRayObstruction.three_growing_eleven_five_nine_zero_back_impossible

theorem audited_three_growing_eleven_five_nine_reflected_one
    (f a e d : Nat → Nat) (N i : Nat)
    (hf : Admissible N f) (ha : Admissible (N+1) a)
    (he : Admissible (N+2) e) (hd : Admissible (N+3) d)
    (hi0 : 0<i) (hi : i<N)
    (hFG : carry f N=1) (hAG : carry a (N+1)=1)
    (hEG : carry e (N+2)=1)
    (hFA : nextColumns f N i=a i)
    (hAE : nextColumns a (N+1) i=e i)
    (hED : ∀ j, j<N+3 → nextColumns e (N+2) j=d j)
    (hPrev : f (i-1)=11 ∧ a (i-1)=5 ∧ e (i-1)=9)
    (hLow : carry f i=1 ∧ carry a i=0 ∧ carry e i=1)
    (hBackPrevious : backCarry f N (i-1)=1 ∧
      backCarry a (N+1) (i-1)=0 ∧ backCarry e (N+2) (i-1)=0)
    (hF : f i=2 ∨ f i=11) :
    backCarry d (N+3) i=1  := by
  exact P196.Direct196Nongrowth.ElevenFiveNineRayObstruction.three_growing_eleven_five_nine_reflected_one f a e d N i hf ha he hd hi0 hi hFG hAG hEG hFA hAE hED hPrev hLow hBackPrevious hF

#print axioms P196.Direct196Nongrowth.ElevenFiveNineRayObstruction.three_growing_eleven_five_nine_reflected_one

end P196.Direct196Nongrowth.ElevenFiveNineRayObstructionImportedAudit
