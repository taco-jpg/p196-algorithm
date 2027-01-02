import P196.Direct196Nongrowth.TwoEntry1191ZeroSigmaOneObstruction
import P196.Direct196Nongrowth.Earlier100ThirdActual196

/-!
SOURCE_ONLY_UNCOMPILED. Bounded existing-interface comparison.
The existing return theorem is restated only as a complete type assertion.
The final Prop query is OPEN; it is neither a theorem nor an assumed axiom.
No further physical control, selector, or actual196 occurrence is introduced.
-/
namespace Direct196Nongrowth.TwoEntry1191SigmaOneHistoryGap

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntry1191ZeroEarlier
open Direct196Nongrowth.TwoEntry1191ZeroGrowingImage
open Direct196Nongrowth.TwoEntry1191ZeroSigmaOneObstruction
open P196.Direct196Nongrowth.Earlier100SecondColumn
open P196.Direct196Nongrowth.Earlier100AgePruning
open P196.Direct196Nongrowth.Earlier100ThirdColumn

set_option autoImplicit false
set_option Elab.async false

/-- Exact existing supplier, including every result-type let. -/
example : ∀ (T L W : Nat) (p g : Nat → Nat)
    (hT : 8 ≤ T)
    (hp : Canonical (orbit 196 (T - 6)) p L)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hL : 3 ≤ L) (hu0 : columnSum p L 0 = 11)
    (hcU : carry (columnSum p L) L = 1)
    (hcV : carry (nextColumns (columnSum p L) L) (L + 1) = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) (L + 1)) (L + 1) = 0)
    (hG : columnSum g W 0 = 11),
  let u := columnSum p L
    let v := nextColumns u L
    let r := nextColumns v (L + 1)
    W = L + 1 ∧
    (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
    u 1 = 7 ∧
    SecondProfiles (u 1) (v 1) (r 1) (columnSum g W 0) (columnSum g W 1)
      (carry u (L - 1)) (carry v (L - 1)) (carry r (L - 1)) ∧
    v 1 = 9 ∧ r 1 = 9 ∧ columnSum g W 1 = 9 ∧ carry u (L - 1) = 0 ∧
    ThirdRelations (u 2) (v 2) (r 2) (columnSum g W 2)
      (carry u (L - 2)) (carry v (L - 2))
      (carry r (L - 2)) (carry u (L - 3)) ∧
    v 2 ≤ 17 ∧ r 2 ≤ 15 ∧ columnSum g W 2 ≤ 11 ∧
    SourceThirdCases (u 2) :=
  @P196.Direct196Nongrowth.Earlier100ThirdActual196.actual196100_eleven_third_restrictions

/-- The target at t-2 fixes the original supplier clock to t+1. -/
theorem same_target_clock (t T : Nat) (time : 110≤t)
    (sameTarget : T-3=t-2) :
    T=t+1 ∧ T-6=t-5 := by
  omega

/-- The actual image's full old record remains first. It supplies a flat
head7 inlet at t-5, so the head11/growing inlet required by the checked
return interface is incompatible with that SAME supplied u. -/
theorem same_supplied_image_return_mismatch
    (t K : Nat) (v : Nat → Nat)
    (image : SevenImageOfGrowingZeroAt t K v) :
    SevenImageOfGrowingZeroAt t K v ∧
    ∃ u : Nat → Nat,
      Canonical (orbit 196 (t-5)) u K ∧
      SameIncomingDigits u v K K ∧
      carry (columnSum u K) K=0 ∧ columnSum u K 0=7 ∧
      carry (columnSum u K) 1=0 ∧ carry (columnSum u K) 2=0 ∧
      carry (columnSum u K) (K-1)=0 ∧
      v 0=7 ∧ v (K-1)=7 ∧
      columnSum u K 1=2+4*carry (columnSum v K) (K-1) ∧
      carry (columnSum u K) (K-2)=carry (columnSum v K) (K-1) ∧
      ¬ (columnSum u K 0=11 ∧ carry (columnSum u K) K=1) := by
  have whole := image
  obtain ⟨u,canonical,edge,flat,head,one,two,far,
    units,leading,second,reflected⟩ := image
  refine ⟨whole,u,canonical,edge,flat,head,one,two,far,
    units,leading,second,reflected,?_⟩
  intro returnInlet
  omega

/- OPEN universal branch obligation. The first17 binders are literal
from the existing original G_K2/1191 supplier. zero is the selected q3=0
arm. The additional canonical v, exact width and actual growth fields
come from that SAME supplied t-4 branch; none is a replacement row.
Proving this proposition would remove only the retained growing branch.
The flat earlier branch and unrestricted G_K2 would still require work. -/
#check ((
  ∀ (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u, u≤t → ¬ Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1)))
    (W : Nat) (e g : Nat → Nat)
    (flat : carry (columnSum d L) L=0)
    (low : ∀ i, i<L → columnSum d L i≤9)
    (incoming : Canonical (orbit 196 (t-2)) g W)
    (growing : carry (columnSum g W) W=1)
    (later : ∀ u, t-2<u → u≤t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K=0)
    (profile : IncomingEntryProfiledRun t L 2 W d e g)
    (prefix1191 : columnSum g W 0=11 ∧ columnSum g W 1=9 ∧
      columnSum g W 2=1),
    columnSum g W 3=0 →
    ∀ (K : Nat) (v : Nat → Nat),
      Canonical (orbit 196 (t-4)) v K →
      K+1=W →
      carry (columnSum v K) K=1 →
      False) : Prop)

#print axioms same_target_clock
#print axioms same_supplied_image_return_mismatch

end Direct196Nongrowth.TwoEntry1191SigmaOneHistoryGap
