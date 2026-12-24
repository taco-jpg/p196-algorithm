import P196.X07AdaptiveZeros.Local
import P196.X07AdaptiveZeros.ZeroPadding

/-! Transport the existing tracked-gap update through equal actual carries.
The right-endpoint bound is retained so natural subtraction commutes with
the inserted width. No overflow or boundary carry is selected independently. -/
namespace X07AdaptiveZeros.ZeroPaddingGap

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem gapStep_of_carry_transport
    (q Q : Nat → Nat) (L lo hi d : Nat)
    (hwidth : carry Q (L+2*d)=carry q L)
    (hleft : carry Q lo=carry q lo)
    (hright : carry Q (L+2*d-(hi+d))=carry q (L-hi))
    (hbound : carry q (L-hi)≤hi) :
    gapStep Q (L+2*d) (lo,hi+d)=
      ((gapStep q L (lo,hi)).1,(gapStep q L (lo,hi)).2+d) := by
  by_cases hg : carry q L=0
  · simp only [gapStep,hwidth,hg,if_true,hleft,hright]
    apply Prod.ext
    · rfl
    · simp only
      omega
  · simp only [gapStep,hwidth,hg,if_false]

/-- The gap endpoints use the same source row and both actual cut carries.
The positive right endpoint supplies the bound needed for natural subtraction. -/
theorem gapStep_symmetricPad_of_cuts
    (q : Nat → Nat) (L lo hi p d : Nat)
    (ha : Admissible L q)
    (hlo : lo≤p) (hmid : p≤hi) (hhi : hi≤L-p) (hpositive : 0<hi)
    (hleft : carry q p=0) (hright : carry q (L-p)=0) :
    gapStep (ZeroPadding.symmetricPad q L p d) (L+2*d) (lo,hi+d)=
      ((gapStep q L (lo,hi)).1,(gapStep q L (lo,hi)).2+d) := by
  have hsep : 2*p≤L := by omega
  apply gapStep_of_carry_transport q (ZeroPadding.symmetricPad q L p d) L lo hi d
  · exact ZeroPadding.carry_high q L p d L hsep hleft hright (by omega)
  · exact ZeroPadding.carry_low q L p d lo hsep hlo
  · have hc := ZeroPadding.carry_middle q L p d (L-hi) hsep hleft
      (by omega) (by omega)
    have he : L+2*d-(hi+d)=(L-hi)+d := by omega
    simpa only [he] using hc
  · have hc := carry_bounded q L ha.2.2.1 (L-hi) (by omega)
    omega

/-- Two adjacent actual zero columns discharge both cut-carry premises. -/
theorem gapStep_symmetricPad
    (q : Nat → Nat) (L lo hi p d : Nat)
    (ha : Admissible L q) (hp : 1≤p)
    (hlo : lo≤p) (hmid : p≤hi) (hhi : hi≤L-p)
    (hz0 : q (p-1)=0) (hz1 : q p=0) :
    gapStep (ZeroPadding.symmetricPad q L p d) (L+2*d) (lo,hi+d)=
      ((gapStep q L (lo,hi)).1,(gapStep q L (lo,hi)).2+d) := by
  have hsep : 2*p≤L := by omega
  have hc := ZeroPadding.zero_ports q L p ha hp hsep hz0 hz1
  exact gapStep_symmetricPad_of_cuts q L lo hi p d ha hlo hmid hhi
    (by omega) hc.1 hc.2.1

#print axioms gapStep_of_carry_transport
#print axioms gapStep_symmetricPad_of_cuts
#print axioms gapStep_symmetricPad

end X07AdaptiveZeros.ZeroPaddingGap
