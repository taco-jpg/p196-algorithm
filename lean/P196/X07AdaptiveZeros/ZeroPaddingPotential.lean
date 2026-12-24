import P196.X07AdaptiveZeros.ZeroPadding
import P196.X07AdaptiveZeros.FrontFourLive

/-! The same live boundary potential is unchanged when the insertion cut
lies between its left and right frontier samples. Only actual finite-word
agreement is used; no equality of irrelevant infinite tails is required. -/
namespace X07AdaptiveZeros.ZeroPaddingPotential

open DecimalDigits FoldedDecimal ZeroPadding

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem live_potential_shift
    (F : Nat → Nat → Nat → Nat → Nat → Nat → Nat)
    (q Q : Nat → Nat) (L p lo hi d : Nat)
    (hsep : 2*p≤L) (hlo : 4≤lo) (hlop : lo≤p)
    (hphi : p≤hi) (hhi : hi+3<L-p) (hlive : lo<hi)
    (hQ : ∀ i, i<L+2*d → Q i=symmetricPad q L p d i) :
    liveFrontFourBoundaryPotential F Q (lo,hi+d)=
      liveFrontFourBoundaryPotential F q (lo,hi) := by
  have hlow : ∀ i, i<lo → Q i=q i := by
    intro i hi'
    rw [hQ i (by omega)]
    exact pad_low q L p d i hsep (by omega)
  have hright : ∀ j, j≤3 → Q (hi+d+j)=q (hi+j) := by
    intro j hj
    rw [hQ (hi+d+j) (by omega)]
    have hidx : hi+d+j=(hi+j)+d := by omega
    rw [hidx]
    exact pad_middle q L p d (hi+j) hsep (by omega) (by omega)
  have hnew : lo<hi+d := by omega
  have hr0 := hright 0 (by decide)
  simp only [Nat.add_zero] at hr0
  simp only [liveFrontFourBoundaryPotential,Prod.fst,Prod.snd,
    hlive,hnew,if_true,frontFourBoundaryPotential]
  rw [hlow 0 (by omega),hlow 1 (by omega),
    hlow (lo-1) (by omega),hlow (lo-2) (by omega),
    hlow (lo-3) (by omega),hlow (lo-4) (by omega),
    hr0,hright 1 (by decide),hright 2 (by decide),hright 3 (by decide)]

theorem gapLength_shift (lo hi d : Nat) (h : lo≤hi) :
    gapLength (lo,hi+d)=gapLength (lo,hi)+d := by
  simp only [gapLength,Prod.fst,Prod.snd]
  omega

#print axioms live_potential_shift
#print axioms gapLength_shift

end X07AdaptiveZeros.ZeroPaddingPotential
