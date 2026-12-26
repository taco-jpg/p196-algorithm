import P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L i=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (((u i)=8 ∧ (T i)=17 ∧ (R i)=14 ∧ (Q i)=9 ∧ (carry u (L-(i+1)))=1 ∧ (carry T (L-(i+1)))=0 ∧ (carry R (L-(i+1)))=0 ∧ (carry u (i+1))=0 ∧ (carry T (i+1))=1 ∧ (carry R (i+1))=1) ∨
  ((u i)=8 ∧ (T i)=17 ∧ (R i)=14 ∧ (Q i)=10 ∧ (carry u (L-(i+1)))=1 ∧ (carry T (L-(i+1)))=0 ∧ (carry R (L-(i+1)))=1 ∧ (carry u (i+1))=0 ∧ (carry T (i+1))=1 ∧ (carry R (i+1))=1) ∨
  ((u i)=8 ∧ (T i)=17 ∧ (R i)=15 ∧ (Q i)=11 ∧ (carry u (L-(i+1)))=1 ∧ (carry T (L-(i+1)))=1 ∧ (carry R (L-(i+1)))=0 ∧ (carry u (i+1))=0 ∧ (carry T (i+1))=1 ∧ (carry R (i+1))=1) ∨
  ((u i)=9 ∧ (T i)=18 ∧ (R i)=16 ∧ (Q i)=14 ∧ (carry u (L-(i+1)))=0 ∧ (carry T (L-(i+1)))=0 ∧ (carry R (L-(i+1)))=1 ∧ (carry u (i+1))=0 ∧ (carry T (i+1))=1 ∧ (carry R (i+1))=1)) := by
  simpa only [P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary.ZeroLowOneOneRows] using
    P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary.actual_zero_low_one_one_rows u L i hu hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover

example
    (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hiE : i<E)
    (hPrevious : e (i-1)=9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L i=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=14) :
    (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let alpha := carry e (E-(i-1))
  let beta := carry e (E-i)
  let delta := carry e (E-(i+1))
  let ell := carry e (i+1)
  e (i-1)=9*alpha ∧ carry e i=alpha ∧
  alpha≤1 ∧ beta≤1 ∧ delta≤1 ∧ ell≤1 ∧
  ((e (i-1)=0 ∧ alpha=0 ∧ carry e i=0) ∨
    (e (i-1)=9 ∧ alpha=1 ∧ carry e i=1)) ∧
  u i+10*alpha=output e i+9*alpha+beta ∧
  output e i+10*ell=e i+alpha ∧
  e i+beta=u i+10*ell ∧
  (((u i)=8 ∧ (T i)=17 ∧ (R i)=14 ∧ (Q i)=9 ∧ (carry u (L-(i+1)))=1 ∧ (carry T (L-(i+1)))=0 ∧ (carry R (L-(i+1)))=0 ∧ (carry u (i+1))=0 ∧ (carry T (i+1))=1 ∧ (carry R (i+1))=1) ∨
  ((u i)=8 ∧ (T i)=17 ∧ (R i)=14 ∧ (Q i)=10 ∧ (carry u (L-(i+1)))=1 ∧ (carry T (L-(i+1)))=0 ∧ (carry R (L-(i+1)))=1 ∧ (carry u (i+1))=0 ∧ (carry T (i+1))=1 ∧ (carry R (i+1))=1) ∨
  ((u i)=8 ∧ (T i)=17 ∧ (R i)=15 ∧ (Q i)=11 ∧ (carry u (L-(i+1)))=1 ∧ (carry T (L-(i+1)))=1 ∧ (carry R (L-(i+1)))=0 ∧ (carry u (i+1))=0 ∧ (carry T (i+1))=1 ∧ (carry R (i+1))=1) ∨
  ((u i)=9 ∧ (T i)=18 ∧ (R i)=16 ∧ (Q i)=14 ∧ (carry u (L-(i+1)))=0 ∧ (carry T (L-(i+1)))=0 ∧ (carry R (L-(i+1)))=1 ∧ (carry u (i+1))=0 ∧ (carry T (i+1))=1 ∧ (carry R (i+1))=1)) ∧
  (let alpha := carry e (E-(i-1))
  let beta := carry e (E-i)
  let delta := carry e (E-(i+1))
  let ell := carry e (i+1)
  (u i=8 ∧ e i=8+9*beta ∧ ell=beta ∧
    ((e i=8 ∧ beta=0 ∧ ell=0 ∧ alpha=0 ∧ e (i-1)=0) ∨
      (e i=17 ∧ beta=1 ∧ ell=1))) ∨
  (u i=9 ∧ e i=9+9*beta ∧ ell=beta ∧
    ((e i=9 ∧ beta=0 ∧ ell=0 ∧ alpha=0 ∧ delta=0 ∧ e (i-1)=0) ∨
      (e i=18 ∧ beta=1 ∧ ell=1)))) ∧
  (e (i-1)=9 → beta=1)) := by
  simpa only [P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary.ZeroNineBoundaryProfile,P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary.ZeroLowOneOneRows,P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary.ZeroNineIncomingProfile] using
    P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary.physical_zero_nine_incoming_rows e u E L i he hu hEL heg heu hi0 hiE hPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover

example
    (e u : Nat → Nat) (E L i selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hiE : i<E)
    (hPrevious : e (i-1)=9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hOrder : i≤selected)
    (hSelected : nextColumns (nextColumns (nextColumns u L) L) L selected=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=14)
    (hPrefix : ∀ j, i≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let alpha := carry e (E-(i-1))
  let beta := carry e (E-i)
  let delta := carry e (E-(i+1))
  let ell := carry e (i+1)
  e (i-1)=9*alpha ∧ carry e i=alpha ∧
  alpha≤1 ∧ beta≤1 ∧ delta≤1 ∧ ell≤1 ∧
  ((e (i-1)=0 ∧ alpha=0 ∧ carry e i=0) ∨
    (e (i-1)=9 ∧ alpha=1 ∧ carry e i=1)) ∧
  u i+10*alpha=output e i+9*alpha+beta ∧
  output e i+10*ell=e i+alpha ∧
  e i+beta=u i+10*ell ∧
  (((u i)=8 ∧ (T i)=17 ∧ (R i)=14 ∧ (Q i)=9 ∧ (carry u (L-(i+1)))=1 ∧ (carry T (L-(i+1)))=0 ∧ (carry R (L-(i+1)))=0 ∧ (carry u (i+1))=0 ∧ (carry T (i+1))=1 ∧ (carry R (i+1))=1) ∨
  ((u i)=8 ∧ (T i)=17 ∧ (R i)=14 ∧ (Q i)=10 ∧ (carry u (L-(i+1)))=1 ∧ (carry T (L-(i+1)))=0 ∧ (carry R (L-(i+1)))=1 ∧ (carry u (i+1))=0 ∧ (carry T (i+1))=1 ∧ (carry R (i+1))=1) ∨
  ((u i)=8 ∧ (T i)=17 ∧ (R i)=15 ∧ (Q i)=11 ∧ (carry u (L-(i+1)))=1 ∧ (carry T (L-(i+1)))=1 ∧ (carry R (L-(i+1)))=0 ∧ (carry u (i+1))=0 ∧ (carry T (i+1))=1 ∧ (carry R (i+1))=1) ∨
  ((u i)=9 ∧ (T i)=18 ∧ (R i)=16 ∧ (Q i)=14 ∧ (carry u (L-(i+1)))=0 ∧ (carry T (L-(i+1)))=0 ∧ (carry R (L-(i+1)))=1 ∧ (carry u (i+1))=0 ∧ (carry T (i+1))=1 ∧ (carry R (i+1))=1)) ∧
  (let alpha := carry e (E-(i-1))
  let beta := carry e (E-i)
  let delta := carry e (E-(i+1))
  let ell := carry e (i+1)
  (u i=8 ∧ e i=8+9*beta ∧ ell=beta ∧
    ((e i=8 ∧ beta=0 ∧ ell=0 ∧ alpha=0 ∧ e (i-1)=0) ∨
      (e i=17 ∧ beta=1 ∧ ell=1))) ∨
  (u i=9 ∧ e i=9+9*beta ∧ ell=beta ∧
    ((e i=9 ∧ beta=0 ∧ ell=0 ∧ alpha=0 ∧ delta=0 ∧ e (i-1)=0) ∨
      (e i=18 ∧ beta=1 ∧ ell=1)))) ∧
  (e (i-1)=9 → beta=1)) ∧
    i≤selected ∧ (Q selected=10 ∨ Q selected=11 ∨ Q selected=14) ∧
    (∀ j, i≤j → j<selected → Q j=9) ∧
    (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let alpha := carry e (E-(i-1))
  let beta := carry e (E-i)
  let ell := carry e (i+1)
  (i<selected ∧
    (((u i)=8 ∧ (T i)=17 ∧ (R i)=14 ∧ (Q i)=9 ∧ (carry u (L-(i+1)))=1 ∧ (carry T (L-(i+1)))=0 ∧ (carry R (L-(i+1)))=0 ∧ (carry u (i+1))=0 ∧ (carry T (i+1))=1 ∧ (carry R (i+1))=1)) ∧
    e i=8+9*beta ∧ ell=beta ∧
    ((e i=8 ∧ beta=0 ∧ ell=0 ∧ alpha=0 ∧ e (i-1)=0) ∨
      (e i=17 ∧ beta=1 ∧ ell=1))) ∨
  (i=selected ∧
    (((u i)=8 ∧ (T i)=17 ∧ (R i)=14 ∧ (Q i)=10 ∧ (carry u (L-(i+1)))=1 ∧ (carry T (L-(i+1)))=0 ∧ (carry R (L-(i+1)))=1 ∧ (carry u (i+1))=0 ∧ (carry T (i+1))=1 ∧ (carry R (i+1))=1) ∨
  ((u i)=8 ∧ (T i)=17 ∧ (R i)=15 ∧ (Q i)=11 ∧ (carry u (L-(i+1)))=1 ∧ (carry T (L-(i+1)))=1 ∧ (carry R (L-(i+1)))=0 ∧ (carry u (i+1))=0 ∧ (carry T (i+1))=1 ∧ (carry R (i+1))=1) ∨
  ((u i)=9 ∧ (T i)=18 ∧ (R i)=16 ∧ (Q i)=14 ∧ (carry u (L-(i+1)))=0 ∧ (carry T (L-(i+1)))=0 ∧ (carry R (L-(i+1)))=1 ∧ (carry u (i+1))=0 ∧ (carry T (i+1))=1 ∧ (carry R (i+1))=1)))) := by
  simpa only [P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary.ZeroNineBoundaryProfile,P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary.ZeroLowOneOneRows,P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary.ZeroNineIncomingProfile,P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary.ZeroNineSelectedPosition,P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary.ZeroLowOneOneStrictRow,P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary.ZeroLowOneOneExitRows] using
    P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary.physical_zero_nine_selected_rows e u E L i selected he hu hEL heg heu hi0 hiE hPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hOrder hSelected hPrefix

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary.actual_zero_low_one_one_rows
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary.physical_zero_nine_incoming_rows
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary.physical_zero_nine_selected_rows
