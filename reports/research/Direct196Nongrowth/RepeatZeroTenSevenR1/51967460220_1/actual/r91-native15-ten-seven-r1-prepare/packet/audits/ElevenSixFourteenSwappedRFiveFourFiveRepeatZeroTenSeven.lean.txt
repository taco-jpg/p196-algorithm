import P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (a e u : Nat → Nat) (A E L i : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ m, m<E → nextColumns a A m=e m)
    (heu : ∀ m, m<L → nextColumns e E m=u m)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQg : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hSmall : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      ∀ m, m<L+1 → nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) m≤9)
    (hBefore : i+1<A/2)
    (hProfile : (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  let j := (i+1)+1;
  let eta := carry u (L-(j+1));
  let theta := carry T (L-(j+1));
  let phi := carry R (L-(j+1));
  a j=14 ∧ e j=4 ∧ u j=10 ∧
  carry a j=0 ∧ carry a (A-j)=1 ∧ carry a (j+1)=1 ∧ carry e (j+1)=0 ∧ carry e (E-j)=0 ∧
  (
let q := Q;
let L := L;
let i := j;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := j;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
) ∧
  (Q j=2 ∨ Q j=4 ∨ Q j=9) ∧
  carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=0 ∧
  ((eta=0 ∧ T j=0 ∧ phi=0 ∧ R j=1+theta ∧
      Q j=2+2*theta ∧ (Q j=2 ∨ Q j=4)) ∨
   (eta=1 ∧ theta=1 ∧ phi=1 ∧ T j=1 ∧ R j=4 ∧ Q j=9))
)) :
    (
(
(
(
    (

     (
   (
    (
    (((
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  let j := (i+1)+1;
  let eta := carry u (L-(j+1));
  let theta := carry T (L-(j+1));
  let phi := carry R (L-(j+1));
  a j=14 ∧ e j=4 ∧ u j=10 ∧
  carry a j=0 ∧ carry a (A-j)=1 ∧ carry a (j+1)=1 ∧ carry e (j+1)=0 ∧ carry e (E-j)=0 ∧
  (
let q := Q;
let L := L;
let i := j;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := j;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
) ∧
  (Q j=2 ∨ Q j=4 ∨ Q j=9) ∧
  carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=0 ∧
  ((eta=0 ∧ T j=0 ∧ phi=0 ∧ R j=1+theta ∧
      Q j=2+2*theta ∧ (Q j=2 ∨ Q j=4)) ∨
   (eta=1 ∧ theta=1 ∧ phi=1 ∧ T j=1 ∧ R j=4 ∧ Q j=9))
) ∧
    (nextColumns (nextColumns (nextColumns u L) L) L ((i+1)+1)=9 →
      (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  let m := ((i+1)+1)+1;
  m<A/2 ∧ u m=14 ∧ T m=9 ∧ R m=9 ∧ Q m=9 ∧
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := m;
let k := 4;
  (k = 4 ∨ k = 5) ∧
  a i = k + 9 * carry a (A-i) ∧
  carry a (i+1) = carry a (A-i) ∧
  e i = 9 ∧ carry e (i+1) = 0 ∧
  carry e (E-i) = 1 ∧ carry e (E-(i+1)) = 1 ∧
  carry u (i+1) = 1 ∧ carry u (L-(i+1)) = 0 ∧
  carry (nextColumns u L) (i+1) = 0 ∧
  carry (nextColumns u L) (L-(i+1)) = 1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1) = 0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1)) = 1
) ∧
  (
let q := Q;
let L := L;
let i := m;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := m;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  let w := nextColumns z (L+1);
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)
)
))) ∧
    (let Q := nextColumns (nextColumns (nextColumns u L) L) L
     let j := (i+1)+1
     (Q j=4 ∨ Q j=9) ∧ (Q j=4 → (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := (i+1)+1
  let m := j+1
  m<A ∧ m<L ∧ Q j=4 ∧
  carry u m=1 ∧ carry u (L-m)=0 ∧
  carry T m=0 ∧ carry T (L-m)=1 ∧
  carry R m=0 ∧ carry R (L-m)=0 ∧
  (
let q := Q;
let L := L;
let i := m;
let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    (q i=5 ∨ q i=6 ∨ q i=7 ∨ q i=9 ∨ q i=14 ∨ q i=15 ∨ q i=16) ∧
    (s i=9 ∨ s i=10 ∨ s i=11 ∨ s i=14) ∧ carry s (i+1)=1 ∧
    (q i=5 ∨ q i=14 → s i=9 ∧ carry s (L+1-(i+1))=1 ∧
      t i=0 ∧ r i=1+carry t (L+1-(i+1)) ∧ carry t (i+1)=0) ∧
    (q i=6 ∨ q i=15 → s i=10 ∧ t i=1+carry s (L+1-(i+1)) ∧
      r i=3+2*carry s (L+1-(i+1))+carry t (L+1-(i+1)) ∧
      carry t (i+1)=0) ∧
    (q i=7 ∨ q i=16 → s i=11 ∧ t i=3+carry s (L+1-(i+1)) ∧
      r i=7+2*carry s (L+1-(i+1))+carry t (L+1-(i+1)) ∧
      carry s (L+1-(i+1))+carry t (L+1-(i+1))≤1 ∧ carry t (i+1)=0) ∧
    (q i=9 → carry q (L-(i+1))=1 ∧ carry q (L-i)=1 ∧
      carry q (i+1)=0 ∧ s i=14 ∧ carry s (L+1-(i+1))=0 ∧
      carry t (L+1-(i+1))=0 ∧ t i=9 ∧ r i=9 ∧ carry t (i+1)=1)
) ∧ (
let u := u;
let L := L;
let m := m;
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(m+1))
  let theta := carry T (L-(m+1))
  let phi := carry R (L-(m+1))
  ((u m=5 ∧ T m=11 ∧ R m=2 ∧ Q m=5 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
    (u m=5 ∧ T m=11 ∧ R m=3 ∧ Q m=6 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
    (u m=5 ∧ T m=11 ∧ R m=3 ∧ Q m=7 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
    (u m=5 ∧ T m=12 ∧ R m=4 ∧ Q m=9 ∧ eta=1 ∧ theta=0 ∧ phi=1) ∨
    (u m=6 ∧ T m=13 ∧ R m=7 ∧ Q m=14 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
    (u m=6 ∧ T m=13 ∧ R m=7 ∧ Q m=15 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
    (u m=6 ∧ T m=14 ∧ R m=8 ∧ Q m=16 ∧ eta=1 ∧ theta=0 ∧ phi=0)) ∧
  (u m=5 ∨ u m=6) ∧
  carry u (m+1)=0 ∧ carry T (m+1)=1 ∧ carry R (m+1)=0 ∧
  eta≤1 ∧ theta≤1 ∧ phi≤1
) ∧
  e m=u m+5 ∧ carry e m=0 ∧ carry e (E-m)=1 ∧ carry e (m+1)=1 ∧
  carry a m=1 ∧ a m=u m+9*carry a (A-m) ∧
  carry a (m+1)=carry a (A-m) ∧ carry a (A-m)≤1
)))) ∧
    ((i+1)+1)+1<A/2
    ) ∧
    (
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let j := (i+1)+1
    let m := j+1
    Q j=4 → Q m=5 →
    let k := m+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    (u m=5 ∧ T m=11 ∧ R m=2 ∧ Q m=5 ∧
      S m=9 ∧ Z m=0 ∧ W m=1+carry Z (L+1-(m+1))) ∧
    (carry u (m+1)=0 ∧ carry u (L-(m+1))=0 ∧
      carry T (m+1)=1 ∧ carry T (L-(m+1))=0 ∧
      carry R (L-(m+1))=1 ∧ carry Q (L-m)=0 ∧
      carry S (m+1)=1 ∧ carry S (L+1-(m+1))=1 ∧ carry Z (m+1)=0) ∧
    carry R k=0 ∧ carry Q k=0 ∧
    ((u k=2 ∨ u k=3 ∨ u k=4) ∧
    e k=u k+8 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1 ∧
    a k=u k+3+9*carry a (A-k) ∧ carry a (k+1)=carry a (A-k) ∧
    carry a (A-k)≤1 ∧ carry a k=carry a (A-m) ∧ carry e k=1 ∧
    (a m=5 ∨ a m=14) ∧ carry a (A-m)≤1) ∧
    k<A/2
    )
    ) ∧
    (
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let j := (i+1)+1
    let m := j+1
    let k := m+1
    Q j=4 → Q m=5 →
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    ((u k)=2 ∧ (T k)=4 ∧ (R k)=9 ∧ (Q k)=9 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=1) ∨
    ((u k)=2 ∧ (T k)=5 ∧ (R k)=12 ∧ (Q k)=4 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=1 ∧ (carry R (L-(k+1)))=0) ∨
    ((u k)=2 ∧ (T k)=5 ∧ (R k)=12 ∧ (Q k)=5 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=1 ∧ (carry R (L-(k+1)))=1) ∨
    ((u k)=3 ∧ (T k)=6 ∧ (R k)=13 ∧ (Q k)=6 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=0) ∨
    ((u k)=3 ∧ (T k)=6 ∧ (R k)=14 ∧ (Q k)=9 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=1 ∧ (carry R (L-(k+1)))=1) ∨
    ((u k)=3 ∧ (T k)=7 ∧ (R k)=16 ∧ (Q k)=13 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=1 ∧ (carry R (L-(k+1)))=1) ∨
    ((u k)=4 ∧ (T k)=8 ∧ (R k)=17 ∧ (Q k)=14 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=0) ∨
    ((u k)=4 ∧ (T k)=8 ∧ (R k)=17 ∧ (Q k)=15 ∧ (carry u (L-(k+1)))=0 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=1) ∨
    ((u k)=4 ∧ (T k)=9 ∧ (R k)=9 ∧ (Q k)=9 ∧ (carry u (L-(k+1)))=1 ∧ (carry T (L-(k+1)))=0 ∧ (carry R (L-(k+1)))=1)
    )
    ) ∧
    (
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let j := (i+1)+1
    let m := j+1
    let k := m+1
    Q j=4 → Q m=5 → Q k=5 →
    let p := k+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u p=9 ∧ T p=9 ∧ R p=9 ∧ Q p=0 ∧
    carry u (L-(p+1))=1 ∧ carry T (L-(p+1))=1 ∧ carry R (L-(p+1))=1 ∧
    carry u (p+1)=0 ∧ carry T (p+1)=0 ∧ carry R (p+1)=1 ∧
    e p=8 ∧ carry e p=1 ∧ carry e (E-p)=0 ∧ carry e (p+1)=0 ∧
    a p=3+9*carry a (A-p) ∧ carry a (p+1)=carry a (A-p) ∧
    carry a (A-p)≤1 ∧ carry a p=carry a (A-k) ∧
    (a k=5 ∨ a k=14) ∧ carry a (A-k)≤1
    )
    ) ∧
    (
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let j := (i+1)+1
    let m := j+1
    let k := m+1
    Q j=4 → Q m=5 → Q k=5 →
    let p := k+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let S := nextColumns Q L
    let Z := nextColumns S (L+1)
    let W := nextColumns Z (L+1)
    carry Q (L-k)=0 ∧ carry Q (L-p)=0 ∧ carry Q p=0 ∧
    S k=10 ∧ S p=5 ∧
    carry S k=1 ∧ carry S (L+1-k)=1 ∧
    carry S p=1 ∧ carry S (L+1-p)=0 ∧
    Z k=1 ∧ carry Z k=0 ∧ carry Z p=0 ∧
    Z p=11+carry S (L+1-(p+1)) ∧ carry Z (L+1-p)=1 ∧
    W k=3 ∧
    W p=2+2*carry S (L+1-(p+1))+carry Z (L+1-(p+1)) ∧
    carry S (L+1-(p+1))≤1 ∧ carry Z (L+1-(p+1))≤1
    )
    ) ∧
    (
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let j := (i+1)+1
    let m := j+1
    let k := m+1
    Q j=4 → Q m=5 → Q k=5 → k+1<A/2
    )
    ) ∧
    (
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let j := (i+1)+1
    let m := j+1
    let k := m+1
    Q j=4 → Q m=5 → Q k=5 →
    let p := k+1
let r := p+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (carry u (L-(r+1))≤1 ∧ carry T (L-(r+1))≤1 ∧ carry R (L-(r+1))≤1 ∧
      (
  ((u r)=9 ∧ (T r)=9 ∧ (R r)=9 ∧ (Q r)=0 ∧ (carry u (L-(r+1)))=1 ∧ (carry T (L-(r+1)))=1 ∧ (carry R (L-(r+1)))=1) ∨
  ((u r)=14 ∧ (T r)=9 ∧ (R r)=9 ∧ (Q r)=0 ∧ (carry u (L-(r+1)))=1 ∧ (carry T (L-(r+1)))=1 ∧ (carry R (L-(r+1)))=1) ∨
  ((u r)=17 ∧ (T r)=14 ∧ (R r)=9 ∧ (Q r)=0 ∧ (carry u (L-(r+1)))=0 ∧ (carry T (L-(r+1)))=1 ∧ (carry R (L-(r+1)))=1) ∨
  ((u r)=17 ∧ (T r)=15 ∧ (R r)=10+(carry T (L-(r+1))) ∧ (Q r)=1+2*(carry T (L-(r+1)))+(carry R (L-(r+1))) ∧ (carry u (L-(r+1)))=1) ∨
  ((u r)=18 ∧ (T r)=16+(carry u (L-(r+1))) ∧ (R r)=12+2*(carry u (L-(r+1)))+(carry T (L-(r+1))) ∧ (Q r)=5+4*(carry u (L-(r+1)))+2*(carry T (L-(r+1)))+(carry R (L-(r+1)))))) ∧
    2≤e r ∧ e r≤13 ∧
    carry a (r+1)=carry a (A-r) ∧ carry a (A-r)≤1 ∧
    ((u r=9 ∧ e r=10 ∧ carry e (E-r)=1 ∧ carry e (r+1)=1 ∧
        a r=7+9*carry a (A-r)) ∨
     (u r=14 ∧ e r=6 ∧ carry e (E-r)=0 ∧ carry e (r+1)=0 ∧
        a r=3+9*carry a (A-r)) ∨
     (u r=17 ∧ e r=9 ∧ carry e (E-r)=0 ∧ carry e (r+1)=0 ∧
        carry e (E-(r+1))=0 ∧ a r=6+9*carry a (A-r)) ∨
     (u r=18 ∧ e r=9 ∧ carry e (E-r)=1 ∧ carry e (r+1)=0 ∧
        carry e (E-(r+1))=1 ∧ a r=6+9*carry a (A-r)))
    )
    ) ∧
    (
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let j := (i+1)+1
    let m := j+1
    let k := m+1
    Q j=4 → Q m=5 → Q k=5 →
    let p := k+1
    let r := p+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let theta := carry T (L-(r+1))
    let phi := carry R (L-(r+1))
    (Q r=0 ∨ Q r=1 ∨ Q r=2 ∨ Q r=4 ∨ Q r=5 ∨
      Q r=6 ∨ Q r=7 ∨ Q r=9 ∨ Q r=10 ∨ Q r=11) ∧
    (u r=17 ∧ T r=15 → theta≤phi) ∧
    (u r=18 → theta+phi≤1)
    )
    ) ∧
    (
    let Q := nextColumns (nextColumns (nextColumns u L) L) L
    let j := (i+1)+1
    let m := j+1
    let k := m+1
    Q j=4 → Q m=5 → Q k=5 →
    let p := k+1
    let r := p+1
    u r=9 →
    let b := r+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (
u b=9 ∧ T b=9 ∧ R b=9 ∧ Q b=0 ∧
    carry u (L-(b+1))=1 ∧ carry T (L-(b+1))=1 ∧ carry R (L-(b+1))=1 ∧
    carry u (b+1)=0 ∧ carry T (b+1)=0 ∧ carry R (b+1)=1
    ) ∧
    (
6≤e b ∧ e b≤17 ∧
    ((e b=8 ∧ carry e (E-b)=0 ∧ carry e (b+1)=0 ∧
        a b=1+9*carry a (A-b) ∧
        carry a (b+1)=carry a (A-b) ∧ carry a (A-b)≤1) ∨
     (e b=17 ∧ carry e (E-b)=1 ∧ carry e (b+1)=1 ∧
        a b=9 ∧ carry a (A-b)=1 ∧ carry a (A-(b+1))=1 ∧
        carry a (b+1)=0 ∧ carry a (A-r)=0 ∧ carry a b=0 ∧ a r=7))
    )
    ) := by
  exact P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven.same_rows_five_four_five_repeat_zero_ten_seven a e u A E L i ha he hu hAE hEL hag heg hae heu
    hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven.same_rows_five_four_five_repeat_zero_ten_seven
