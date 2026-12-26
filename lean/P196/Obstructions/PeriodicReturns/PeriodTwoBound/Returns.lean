import P196.Obstructions.PeriodicReturns.PeriodTwoBound.Partition

/-! Positive growth forces an actual overflow and bounds every surviving
primitive alternating band, without fixing phases, locations or clock. -/

namespace PaperPeriodTwoBound

open Agent109 PaperIsolatedInterfaces PaperThreeRun

def Alternating (W : Word) : Prop := ∀ i,(hi : i+1<W.length) → W[i]≠W[i+1]

theorem growing_return_band_bound (W A V C : Word) (r B m : Nat)
    (hv : ValidWord W) (hp : HasPartition W r B)
    (hg : W.length<(wordIter W m).length) (he : wordIter W m=A++V++C)
    (ha : Alternating V) : V.length≤B+(4*m+1)*r+m := by
  have ho:=(word_growth_iff_overflow W m hv).mp hg
  have hb:=finite_word_bound W r B m hv hp ho
  rw [he] at hb
  exact alternating_subword_bound A V C _ ha hb

theorem no_unbounded_alternating_return (W A V C : Nat → Word) (r B m : Nat)
    (hv : ∀ k,ValidWord (W k)) (hp : ∀ k,HasPartition (W k) r B)
    (hg : ∀ k,(W k).length<(wordIter (W k) m).length)
    (he : ∀ k,wordIter (W k) m=A k++V k++C k)
    (ha : ∀ k,Alternating (V k)) (hu : ∀ K,∃ k,K<(V k).length) : False := by
  obtain ⟨k,hk⟩:=hu (B+(4*m+1)*r+m)
  have hb:=growing_return_band_bound (W k) (A k) (V k) (C k) r B m
    (hv k) (hp k) (hg k) (he k) (ha k)
  omega

end PaperPeriodTwoBound
