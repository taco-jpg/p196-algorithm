import P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen
open P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (u : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=1)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0) :
    u i=9 ∨ u i=10 ∨ u i=11 ∨ u i=12 ∨ u i=14 := by
  simpa only [OneOneOneValues,OneOneOneRows,OneOneOneStrictRows,OneOneOneExitRows,OneOneOneIncomingCases,OneOneOneIncomingProfile,OneOneOneNineReturn,EightSeventeenFourteenSeed,EightSeventeenFourteenFollowingProfile,OneOneOneSelectedPosition,ZeroOneOneNineRow,ZeroOneOneElevenRows,CompleteZeroOneOneNine,CompleteZeroOneOneEleven,CompleteZeroOneOneBoundary] using
    (P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete.actual_zero_one_one_back_one_zero_zero_range u L i hu hi hU0 hT0 hUL hUB hTL hTB hRB)

example
    (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hiE : i<E)
    (hPrevious : e (i-1)=8+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=1)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hTTwo : carry (nextColumns u L) 2=1)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L i=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=14) :
    ((i)+1<(E) ∧ (u) (i)≠10 ∧ (u) (i)≠12 ∧
  (((let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  ((u) (i)=9 ∧ T (i)=9 ∧ R (i)=9 ∧ Q (i)=9 ∧ carry (u) ((L)-((i)+1))=1 ∧ carry T ((L)-((i)+1))=0 ∧ carry R ((L)-((i)+1))=0 ∧ carry (u) ((i)+1)=0 ∧ carry T ((i)+1)=1 ∧ carry R ((i)+1)=1)) ∧ (i)+1<(E) ∧ (i)+2<(E) ∧
  (e) (i)=1+9*carry (e) ((E)-(i)) ∧ carry (e) ((i)+1)=carry (e) ((E)-(i)) ∧
  (((e) (i)=1 ∧ carry (e) ((E)-(i))=0 ∧ carry (e) ((i)+1)=0) ∨
    ((e) (i)=10 ∧ carry (e) ((E)-(i))=1 ∧ carry (e) ((i)+1)=1))) ∨
    ((let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  ((u) (i)=11 ∧ T (i)=2 ∧ R (i)=5 ∧ Q (i)=11 ∧ carry (u) ((L)-((i)+1))=0 ∧ carry T ((L)-((i)+1))=0 ∧ carry R ((L)-((i)+1))=0 ∧ carry (u) ((i)+1)=1 ∧ carry T ((i)+1)=0 ∧ carry R ((i)+1)=0) ∨
  ((u) (i)=11 ∧ T (i)=2 ∧ R (i)=6 ∧ Q (i)=14 ∧ carry (u) ((L)-((i)+1))=0 ∧ carry T ((L)-((i)+1))=1 ∧ carry R ((L)-((i)+1))=1 ∧ carry (u) ((i)+1)=1 ∧ carry T ((i)+1)=0 ∧ carry R ((i)+1)=0)) ∧
  (e) (i)=3+9*carry (e) ((E)-(i)) ∧ carry (e) ((i)+1)=carry (e) ((E)-(i)) ∧
  (((e) (i)=3 ∧ carry (e) ((E)-(i))=0 ∧ carry (e) ((i)+1)=0) ∨
    ((e) (i)=12 ∧ carry (e) ((E)-(i))=1 ∧ carry (e) ((i)+1)=1))) ∨
    ((u) (i)=14 ∧ (let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  (let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  (i)+1<(E) ∧ (i)+2<(E) ∧ (u) (i)=14 ∧ T (i)=9 ∧ R (i)=9 ∧ Q (i)=9 ∧
  carry (u) ((L)-((i)+1))=1 ∧ carry T ((L)-((i)+1))=0 ∧ carry R ((L)-((i)+1))=0 ∧
  carry (u) ((i)+1)=1 ∧ carry T ((i)+1)=1 ∧ carry R ((i)+1)=1 ∧
  (e) (i)=6+9*carry (e) ((E)-(i)) ∧ carry (e) ((i)+1)=carry (e) ((E)-(i)) ∧
  (((e) (i)=6 ∧ carry (e) ((E)-(i))=0 ∧ carry (e) ((i)+1)=0) ∨
    ((e) (i)=15 ∧ carry (e) ((E)-(i))=1 ∧ carry (e) ((i)+1)=1))) ∧
  ((Q ((i)+1)=9 ∨ Q ((i)+1)=10 ∨ Q ((i)+1)=11 ∨ Q ((i)+1)=14) →
    (let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  ((((u) ((i)+1))=10 ∧ (T ((i)+1))=1 ∧ (R ((i)+1))=4 ∧ (Q ((i)+1))=9 ∧ (carry (u) ((L)-(((i)+1)+1)))=0 ∧ (carry T ((L)-(((i)+1)+1)))=1 ∧ (carry R ((L)-(((i)+1)+1)))=0 ∧ (carry (u) (((i)+1)+1))=1 ∧ (carry T (((i)+1)+1))=0 ∧ (carry R (((i)+1)+1))=0) ∨
  (((u) ((i)+1))=10 ∧ (T ((i)+1))=1 ∧ (R ((i)+1))=4 ∧ (Q ((i)+1))=10 ∧ (carry (u) ((L)-(((i)+1)+1)))=0 ∧ (carry T ((L)-(((i)+1)+1)))=1 ∧ (carry R ((L)-(((i)+1)+1)))=1 ∧ (carry (u) (((i)+1)+1))=1 ∧ (carry T (((i)+1)+1))=0 ∧ (carry R (((i)+1)+1))=0) ∨
  (((u) ((i)+1))=10 ∧ (T ((i)+1))=2 ∧ (R ((i)+1))=5 ∧ (Q ((i)+1))=11 ∧ (carry (u) ((L)-(((i)+1)+1)))=1 ∧ (carry T ((L)-(((i)+1)+1)))=0 ∧ (carry R ((L)-(((i)+1)+1)))=0 ∧ (carry (u) (((i)+1)+1))=1 ∧ (carry T (((i)+1)+1))=0 ∧ (carry R (((i)+1)+1))=0) ∨
  (((u) ((i)+1))=10 ∧ (T ((i)+1))=2 ∧ (R ((i)+1))=6 ∧ (Q ((i)+1))=14 ∧ (carry (u) ((L)-(((i)+1)+1)))=1 ∧ (carry T ((L)-(((i)+1)+1)))=1 ∧ (carry R ((L)-(((i)+1)+1)))=1 ∧ (carry (u) (((i)+1)+1))=1 ∧ (carry T (((i)+1)+1))=0 ∧ (carry R (((i)+1)+1))=0) ∨
  (((u) ((i)+1))=11 ∧ (T ((i)+1))=4 ∧ (R ((i)+1))=9 ∧ (Q ((i)+1))=9 ∧ (carry (u) ((L)-(((i)+1)+1)))=1 ∧ (carry T ((L)-(((i)+1)+1)))=0 ∧ (carry R ((L)-(((i)+1)+1)))=0 ∧ (carry (u) (((i)+1)+1))=1 ∧ (carry T (((i)+1)+1))=0 ∧ (carry R (((i)+1)+1))=1) ∨
  (((u) ((i)+1))=14 ∧ (T ((i)+1))=9 ∧ (R ((i)+1))=9 ∧ (Q ((i)+1))=9 ∧ (carry (u) ((L)-(((i)+1)+1)))=0 ∧ (carry T ((L)-(((i)+1)+1)))=0 ∧ (carry R ((L)-(((i)+1)+1)))=0 ∧ (carry (u) (((i)+1)+1))=1 ∧ (carry T (((i)+1)+1))=1 ∧ (carry R (((i)+1)+1))=1)) ∧
  (let beta := carry (e) ((E)-((i)+1))
  let ell := carry (e) (((i)+1)+1)
  ((u) ((i)+1)=10 ∧ (e) ((i)+1)=4+9*beta ∧ ell=beta ∧
    (((e) ((i)+1)=4 ∧ beta=0 ∧ ell=0) ∨ ((e) ((i)+1)=13 ∧ beta=1 ∧ ell=1))) ∨
  ((u) ((i)+1)=11 ∧ (e) ((i)+1)=5+9*beta ∧ ell=beta ∧
    (((e) ((i)+1)=5 ∧ beta=0 ∧ ell=0) ∨ ((e) ((i)+1)=14 ∧ beta=1 ∧ ell=1))) ∨
  ((u) ((i)+1)=14 ∧ (e) ((i)+1)=8+9*beta ∧ ell=beta ∧
    (((e) ((i)+1)=8 ∧ beta=0 ∧ ell=0) ∨ ((e) ((i)+1)=17 ∧ beta=1 ∧ ell=1))))) ∧
    ((u) ((i)+1)=14 → (let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  ((i)+2)<(E) ∧ (u) ((i)+2)=9 ∧ T ((i)+2)=9 ∧ R ((i)+2)=9 ∧ Q ((i)+2)=9 ∧
  carry (u) ((i)+2)=1 ∧ carry (u) ((L)-((i)+2))=0 ∧
  carry T ((i)+2)=1 ∧ carry T ((L)-((i)+2))=0 ∧
  carry R ((i)+2)=1 ∧ carry R ((L)-((i)+2))=0 ∧
  carry (u) ((L)-(((i)+2)+1))=0 ∧ carry T ((L)-(((i)+2)+1))=0 ∧ carry R ((L)-(((i)+2)+1))=0 ∧
  carry (u) (((i)+2)+1)=1 ∧ carry T (((i)+2)+1)=1 ∧ carry R (((i)+2)+1)=1 ∧
  (e) ((i)+2)=1+9*carry (e) ((E)-((i)+2)) ∧ carry (e) (((i)+2)+1)=carry (e) ((E)-((i)+2)) ∧
  (((e) ((i)+2)=1 ∧ carry (e) ((E)-((i)+2))=0 ∧ carry (e) (((i)+2)+1)=0) ∨
    ((e) ((i)+2)=10 ∧ carry (e) ((E)-((i)+2))=1 ∧ carry (e) (((i)+2)+1)=1))))))))) := by
  simpa only [OneOneOneValues,OneOneOneRows,OneOneOneStrictRows,OneOneOneExitRows,OneOneOneIncomingCases,OneOneOneIncomingProfile,OneOneOneNineReturn,EightSeventeenFourteenSeed,EightSeventeenFourteenFollowingProfile,OneOneOneSelectedPosition,ZeroOneOneNineRow,ZeroOneOneElevenRows,CompleteZeroOneOneNine,CompleteZeroOneOneEleven,CompleteZeroOneOneBoundary] using
    (P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete.physical_eight_seventeen_zero_one_one_complete e u E L i he hu hEL heg heu hi0 hiE hPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hTTwo hCover)

example
    (e u : Nat → Nat) (E L i selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hiE : i<E)
    (hPrevious : e (i-1)=8+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=1)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hTTwo : carry (nextColumns u L) 2=1)
    (hOrder : i≤selected) (hSelectedRoom : selected<L)
    (hSelected : nextColumns (nextColumns (nextColumns u L) L) L selected=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=14)
    (hPrefix : ∀ j, i≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    ((i)+1<(E) ∧ (u) (i)≠10 ∧ (u) (i)≠12 ∧
  (((let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  ((u) (i)=9 ∧ T (i)=9 ∧ R (i)=9 ∧ Q (i)=9 ∧ carry (u) ((L)-((i)+1))=1 ∧ carry T ((L)-((i)+1))=0 ∧ carry R ((L)-((i)+1))=0 ∧ carry (u) ((i)+1)=0 ∧ carry T ((i)+1)=1 ∧ carry R ((i)+1)=1)) ∧ (i)+1<(E) ∧ (i)+2<(E) ∧
  (e) (i)=1+9*carry (e) ((E)-(i)) ∧ carry (e) ((i)+1)=carry (e) ((E)-(i)) ∧
  (((e) (i)=1 ∧ carry (e) ((E)-(i))=0 ∧ carry (e) ((i)+1)=0) ∨
    ((e) (i)=10 ∧ carry (e) ((E)-(i))=1 ∧ carry (e) ((i)+1)=1))) ∨
    ((let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  ((u) (i)=11 ∧ T (i)=2 ∧ R (i)=5 ∧ Q (i)=11 ∧ carry (u) ((L)-((i)+1))=0 ∧ carry T ((L)-((i)+1))=0 ∧ carry R ((L)-((i)+1))=0 ∧ carry (u) ((i)+1)=1 ∧ carry T ((i)+1)=0 ∧ carry R ((i)+1)=0) ∨
  ((u) (i)=11 ∧ T (i)=2 ∧ R (i)=6 ∧ Q (i)=14 ∧ carry (u) ((L)-((i)+1))=0 ∧ carry T ((L)-((i)+1))=1 ∧ carry R ((L)-((i)+1))=1 ∧ carry (u) ((i)+1)=1 ∧ carry T ((i)+1)=0 ∧ carry R ((i)+1)=0)) ∧
  (e) (i)=3+9*carry (e) ((E)-(i)) ∧ carry (e) ((i)+1)=carry (e) ((E)-(i)) ∧
  (((e) (i)=3 ∧ carry (e) ((E)-(i))=0 ∧ carry (e) ((i)+1)=0) ∨
    ((e) (i)=12 ∧ carry (e) ((E)-(i))=1 ∧ carry (e) ((i)+1)=1))) ∨
    ((u) (i)=14 ∧ (let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  (let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  (i)+1<(E) ∧ (i)+2<(E) ∧ (u) (i)=14 ∧ T (i)=9 ∧ R (i)=9 ∧ Q (i)=9 ∧
  carry (u) ((L)-((i)+1))=1 ∧ carry T ((L)-((i)+1))=0 ∧ carry R ((L)-((i)+1))=0 ∧
  carry (u) ((i)+1)=1 ∧ carry T ((i)+1)=1 ∧ carry R ((i)+1)=1 ∧
  (e) (i)=6+9*carry (e) ((E)-(i)) ∧ carry (e) ((i)+1)=carry (e) ((E)-(i)) ∧
  (((e) (i)=6 ∧ carry (e) ((E)-(i))=0 ∧ carry (e) ((i)+1)=0) ∨
    ((e) (i)=15 ∧ carry (e) ((E)-(i))=1 ∧ carry (e) ((i)+1)=1))) ∧
  ((Q ((i)+1)=9 ∨ Q ((i)+1)=10 ∨ Q ((i)+1)=11 ∨ Q ((i)+1)=14) →
    (let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  ((((u) ((i)+1))=10 ∧ (T ((i)+1))=1 ∧ (R ((i)+1))=4 ∧ (Q ((i)+1))=9 ∧ (carry (u) ((L)-(((i)+1)+1)))=0 ∧ (carry T ((L)-(((i)+1)+1)))=1 ∧ (carry R ((L)-(((i)+1)+1)))=0 ∧ (carry (u) (((i)+1)+1))=1 ∧ (carry T (((i)+1)+1))=0 ∧ (carry R (((i)+1)+1))=0) ∨
  (((u) ((i)+1))=10 ∧ (T ((i)+1))=1 ∧ (R ((i)+1))=4 ∧ (Q ((i)+1))=10 ∧ (carry (u) ((L)-(((i)+1)+1)))=0 ∧ (carry T ((L)-(((i)+1)+1)))=1 ∧ (carry R ((L)-(((i)+1)+1)))=1 ∧ (carry (u) (((i)+1)+1))=1 ∧ (carry T (((i)+1)+1))=0 ∧ (carry R (((i)+1)+1))=0) ∨
  (((u) ((i)+1))=10 ∧ (T ((i)+1))=2 ∧ (R ((i)+1))=5 ∧ (Q ((i)+1))=11 ∧ (carry (u) ((L)-(((i)+1)+1)))=1 ∧ (carry T ((L)-(((i)+1)+1)))=0 ∧ (carry R ((L)-(((i)+1)+1)))=0 ∧ (carry (u) (((i)+1)+1))=1 ∧ (carry T (((i)+1)+1))=0 ∧ (carry R (((i)+1)+1))=0) ∨
  (((u) ((i)+1))=10 ∧ (T ((i)+1))=2 ∧ (R ((i)+1))=6 ∧ (Q ((i)+1))=14 ∧ (carry (u) ((L)-(((i)+1)+1)))=1 ∧ (carry T ((L)-(((i)+1)+1)))=1 ∧ (carry R ((L)-(((i)+1)+1)))=1 ∧ (carry (u) (((i)+1)+1))=1 ∧ (carry T (((i)+1)+1))=0 ∧ (carry R (((i)+1)+1))=0) ∨
  (((u) ((i)+1))=11 ∧ (T ((i)+1))=4 ∧ (R ((i)+1))=9 ∧ (Q ((i)+1))=9 ∧ (carry (u) ((L)-(((i)+1)+1)))=1 ∧ (carry T ((L)-(((i)+1)+1)))=0 ∧ (carry R ((L)-(((i)+1)+1)))=0 ∧ (carry (u) (((i)+1)+1))=1 ∧ (carry T (((i)+1)+1))=0 ∧ (carry R (((i)+1)+1))=1) ∨
  (((u) ((i)+1))=14 ∧ (T ((i)+1))=9 ∧ (R ((i)+1))=9 ∧ (Q ((i)+1))=9 ∧ (carry (u) ((L)-(((i)+1)+1)))=0 ∧ (carry T ((L)-(((i)+1)+1)))=0 ∧ (carry R ((L)-(((i)+1)+1)))=0 ∧ (carry (u) (((i)+1)+1))=1 ∧ (carry T (((i)+1)+1))=1 ∧ (carry R (((i)+1)+1))=1)) ∧
  (let beta := carry (e) ((E)-((i)+1))
  let ell := carry (e) (((i)+1)+1)
  ((u) ((i)+1)=10 ∧ (e) ((i)+1)=4+9*beta ∧ ell=beta ∧
    (((e) ((i)+1)=4 ∧ beta=0 ∧ ell=0) ∨ ((e) ((i)+1)=13 ∧ beta=1 ∧ ell=1))) ∨
  ((u) ((i)+1)=11 ∧ (e) ((i)+1)=5+9*beta ∧ ell=beta ∧
    (((e) ((i)+1)=5 ∧ beta=0 ∧ ell=0) ∨ ((e) ((i)+1)=14 ∧ beta=1 ∧ ell=1))) ∨
  ((u) ((i)+1)=14 ∧ (e) ((i)+1)=8+9*beta ∧ ell=beta ∧
    (((e) ((i)+1)=8 ∧ beta=0 ∧ ell=0) ∨ ((e) ((i)+1)=17 ∧ beta=1 ∧ ell=1))))) ∧
    ((u) ((i)+1)=14 → (let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  ((i)+2)<(E) ∧ (u) ((i)+2)=9 ∧ T ((i)+2)=9 ∧ R ((i)+2)=9 ∧ Q ((i)+2)=9 ∧
  carry (u) ((i)+2)=1 ∧ carry (u) ((L)-((i)+2))=0 ∧
  carry T ((i)+2)=1 ∧ carry T ((L)-((i)+2))=0 ∧
  carry R ((i)+2)=1 ∧ carry R ((L)-((i)+2))=0 ∧
  carry (u) ((L)-(((i)+2)+1))=0 ∧ carry T ((L)-(((i)+2)+1))=0 ∧ carry R ((L)-(((i)+2)+1))=0 ∧
  carry (u) (((i)+2)+1)=1 ∧ carry T (((i)+2)+1)=1 ∧ carry R (((i)+2)+1)=1 ∧
  (e) ((i)+2)=1+9*carry (e) ((E)-((i)+2)) ∧ carry (e) (((i)+2)+1)=carry (e) ((E)-((i)+2)) ∧
  (((e) ((i)+2)=1 ∧ carry (e) ((E)-((i)+2))=0 ∧ carry (e) (((i)+2)+1)=0) ∨
    ((e) ((i)+2)=10 ∧ carry (e) ((E)-((i)+2))=1 ∧ carry (e) (((i)+2)+1)=1))))))))) ∧
    selected<L ∧ (Q selected=10 ∨ Q selected=11 ∨ Q selected=14) ∧
    (∀ j, i≤j → j<selected → Q j=9) ∧
    ((i<selected ∧ (u i=9 ∨ u i=14)) ∨
      (i=selected ∧ u i=11 ∧ (Q i=11 ∨ Q i=14))) := by
  simpa only [OneOneOneValues,OneOneOneRows,OneOneOneStrictRows,OneOneOneExitRows,OneOneOneIncomingCases,OneOneOneIncomingProfile,OneOneOneNineReturn,EightSeventeenFourteenSeed,EightSeventeenFourteenFollowingProfile,OneOneOneSelectedPosition,ZeroOneOneNineRow,ZeroOneOneElevenRows,CompleteZeroOneOneNine,CompleteZeroOneOneEleven,CompleteZeroOneOneBoundary] using
    (P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete.physical_eight_seventeen_zero_one_one_selected e u E L i selected he hu hEL heg heu hi0 hiE hPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hTTwo hOrder hSelectedRoom hSelected hPrefix)

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete.actual_zero_one_one_back_one_zero_zero_range
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete.physical_eight_seventeen_zero_one_one_complete
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete.physical_eight_seventeen_zero_one_one_selected
