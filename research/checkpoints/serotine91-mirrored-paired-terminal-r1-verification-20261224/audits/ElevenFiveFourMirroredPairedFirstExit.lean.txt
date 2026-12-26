import P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (u : Nat → Nat) (E L p : Nat)
    (hu : Admissible L u) (hLE : L=E+1)
    (hp : p<L) (hU0 : carry u L=0)
    (hUL : carry u p=0) (hUB : carry u (L-p)=1)
    (hTB : carry (nextColumns u L) (L-p)=0)
    (hTTwo : carry (nextColumns u L) 2=1) :
    p+1<E := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.mirrored_pair_frontier_room u E L p hu hLE hp hU0 hUL hUB hTB hTTwo

example
    (e u : Nat → Nat) (E L start k selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hTTwo : carry (nextColumns u L) 2=1)
    (hFrame : (
(e) (k)=8+9*carry (e) ((E)-(k)) ∧ carry (e) ((k)+1)=carry (e) ((E)-(k)) ∧
  carry (u) ((k)+1)=0 ∧ carry (u) ((L)-((k)+1))=1 ∧
  carry (nextColumns (u) (L)) ((k)+1)=1 ∧
  carry (nextColumns (u) (L)) ((L)-((k)+1))=0 ∧
  carry (nextColumns (nextColumns (u) (L)) (L)) ((k)+1)=0 ∧
  carry (nextColumns (nextColumns (u) (L)) (L)) ((L)-((k)+1))=1
))
    (hStart : start≤k+1) (hBefore : k+1≤selected)
    (hSelected : (
let Q := nextColumns (nextColumns (nextColumns (u) (L)) (L)) (L)
  let S := nextColumns Q (L)
  let Z := nextColumns S ((L)+1)
  (start)≤(selected) ∧ (selected)<(L) ∧
  (Q (selected)=10 ∨ Q (selected)=11 ∨ Q (selected)=14) ∧
  Q ((selected)-1)=9 ∧ carry Q (selected)=0 ∧
  carry Q ((L)-((selected)-1))=1 ∧
  carry S (selected)=1 ∧ carry S ((L)+1-(selected))=0 ∧
  carry Z (selected)=1 ∧ carry Z ((L)+1-(selected))=0 ∧
  (∀ j, (start)≤j → j<(selected) → Q j=9)
)) :
    (
let Q := nextColumns (nextColumns (nextColumns (u) (L)) (L)) (L)
  let S := nextColumns Q (L)
  let Z := nextColumns S ((L)+1)
  (start)≤(selected) ∧ (selected)<(L) ∧
  (Q (selected)=10 ∨ Q (selected)=11 ∨ Q (selected)=14) ∧
  Q ((selected)-1)=9 ∧ carry Q (selected)=0 ∧
  carry Q ((L)-((selected)-1))=1 ∧
  carry S (selected)=1 ∧ carry S ((L)+1-(selected))=0 ∧
  carry Z (selected)=1 ∧ carry Z ((L)+1-(selected))=0 ∧
  (∀ j, (start)≤j → j<(selected) → Q j=9)
) ∧
    ∃ n, (
  let previous := (k)+2*(n)
  let stop := previous+1
  (
(e) (previous)=8+9*carry (e) ((E)-(previous)) ∧ carry (e) ((previous)+1)=carry (e) ((E)-(previous)) ∧
  carry (u) ((previous)+1)=0 ∧ carry (u) ((L)-((previous)+1))=1 ∧
  carry (nextColumns (u) (L)) ((previous)+1)=1 ∧
  carry (nextColumns (u) (L)) ((L)-((previous)+1))=0 ∧
  carry (nextColumns (nextColumns (u) (L)) (L)) ((previous)+1)=0 ∧
  carry (nextColumns (nextColumns (u) (L)) (L)) ((L)-((previous)+1))=1
) ∧
  stop≤(selected) ∧ stop+1<(E) ∧ (u) stop≠9 ∧
  (∀ r, r<(n) → (
(
(e) ((k)+2*r)=8+9*carry (e) ((E)-((k)+2*r)) ∧ carry (e) (((k)+2*r)+1)=carry (e) ((E)-((k)+2*r)) ∧
  carry (u) (((k)+2*r)+1)=0 ∧ carry (u) ((L)-(((k)+2*r)+1))=1 ∧
  carry (nextColumns (u) (L)) (((k)+2*r)+1)=1 ∧
  carry (nextColumns (u) (L)) ((L)-(((k)+2*r)+1))=0 ∧
  carry (nextColumns (nextColumns (u) (L)) (L)) (((k)+2*r)+1)=0 ∧
  carry (nextColumns (nextColumns (u) (L)) (L)) ((L)-(((k)+2*r)+1))=1
) ∧ ((k)+2*r)+2<(E) ∧ ((k)+2*r)+2<(selected) ∧
(
let p := ((k)+2*r)+1
    let q := p+1
    (    let T := nextColumns (u) (L)
    let R := nextColumns T (L)
    let Q := nextColumns R (L)
    (u) p=9 ∧ T p=9 ∧ R p=9 ∧ Q p=9 ∧
    carry (u) ((L)-(p+1))=1 ∧ carry T ((L)-(p+1))=0 ∧ carry R ((L)-(p+1))=1 ∧
    carry (u) (p+1)=0 ∧ carry T (p+1)=1 ∧ carry R (p+1)=0) ∧
    (    carry (e) ((E)-((k)+2*r))≤1 ∧ carry (e) ((E)-p)≤1 ∧
    carry (e) ((E)-(p+1))≤1 ∧ carry (e) (p+1)≤1 ∧
    (e) p+carry (e) ((E)-p)=1+10*carry (e) (p+1) ∧
    (e) p=1+9*carry (e) ((E)-p) ∧ carry (e) (p+1)=carry (e) ((E)-p) ∧
    (((e) p=1 ∧ carry (e) ((E)-p)=0 ∧ carry (e) (p+1)=0) ∨
      ((e) p=10 ∧ carry (e) ((E)-p)=1 ∧ carry (e) (p+1)=1))) ∧
    (    (    let T := nextColumns (u) (L)
    let R := nextColumns T (L)
    let Q := nextColumns R (L)
    (u) q=9 ∧ T q=9 ∧ R q=9 ∧ Q q=9 ∧
    carry (u) ((L)-(q+1))=1 ∧ carry T ((L)-(q+1))=0 ∧ carry R ((L)-(q+1))=1 ∧
    carry (u) (q+1)=0 ∧ carry T (q+1)=1 ∧ carry R (q+1)=0) ∧
    carry (e) ((E)-(q-1))≤1 ∧ carry (e) ((E)-q)≤1 ∧
    carry (e) ((E)-(q+1))≤1 ∧ carry (e) (q+1)≤1 ∧
    (u) q+carry (e) ((E)-(q-1))=output (e) q+1+carry (e) ((E)-q) ∧
    (e) q+carry (e) ((E)-q)=8+10*carry (e) (q+1) ∧
    (e) q=8+9*carry (e) ((E)-q) ∧ carry (e) (q+1)=carry (e) ((E)-q) ∧
    (((e) q=8 ∧ carry (e) ((E)-q)=0 ∧ carry (e) (q+1)=0) ∨
      ((e) q=17 ∧ carry (e) ((E)-q)=1 ∧ carry (e) (q+1)=1)))
)
)) ∧
  (∀ j, (k)<j → j<stop → (
let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  (u) (j)=9 ∧ T (j)=9 ∧ R (j)=9 ∧ Q (j)=9 ∧
  carry (u) ((L)-((j)+1))=1 ∧ carry T ((L)-((j)+1))=0 ∧
  carry R ((L)-((j)+1))=1 ∧
  carry (u) ((j)+1)=0 ∧ carry T ((j)+1)=1 ∧ carry R ((j)+1)=0
)) ∧
  ((stop<(selected) ∧ (nextColumns (nextColumns (nextColumns (u) (L)) (L)) (L)) stop=9) ∨
    (stop=(selected) ∧
      ((nextColumns (nextColumns (nextColumns (u) (L)) (L)) (L)) stop=10 ∨
       (nextColumns (nextColumns (nextColumns (u) (L)) (L)) (L)) stop=11 ∨ (nextColumns (nextColumns (nextColumns (u) (L)) (L)) (L)) stop=14)))
) := by
  simpa only [P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.MirroredThirdRow,
    P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.MirroredNinePoint,
    P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.MirroredPairFrame,
    P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.MirroredPairProfile,
    P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.MirroredSelectedExit,
    P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.MirroredPairRecord,
    P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.MirroredPairedStop] using
    (P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.mirrored_paired_first_non_nine e u E L start k selected he hu hLE heg heu hU0 hT0 hR0 hTTwo hFrame hStart hBefore hSelected)

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.mirrored_pair_frontier_room
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.mirrored_paired_first_non_nine
