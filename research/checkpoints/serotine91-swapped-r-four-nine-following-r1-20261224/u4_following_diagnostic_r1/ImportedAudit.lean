import P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFourNineFollowing
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun
open P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (f : Nat → Nat) (F : Nat)
    (a e u : Nat → Nat) (A E L i k : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ j, j<E → nextColumns a A j=e j)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQg : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hSmall : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      ∀ j, j<L+1 → nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) j≤9)
    (hi0 : 1≤i)
    (hf : Admissible F f) (hFA : A=F+1)
    (hfg : carry f F=1)
    (hfa : ∀ j, j<A → nextColumns f F j=a j)
    (hBeforeCenter : i<A/2)
    (hframe : (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

)) :
    ∃ r, r<A/2-i ∧
      (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := (i+r);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase k r);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

) ∧
      (u (i+r+1)=4 ∨ u (i+r+1)=5) ∧
      (∀ j, j<r → u (i+j+1)=9) ∧
      (∀ j, j≤r → (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := (i+j);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase k j);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let u := u;
let L := L;
let j := (i+1);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  carry u (L-(j+1))≤1 ∧ carry T (L-(j+1))≤1 ∧
  carry R (L-(j+1))≤1 ∧
  (u j=4 ∨ u j=5 ∨ u j=9) ∧
  ((u j=4 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1) ∨
   (u j=4 ∧ T j=10 ∧ R j=0 ∧ Q j=1 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=4 ∧ T j=10 ∧ R j=0 ∧ Q j=2 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=1 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=4 ∧ T j=10 ∧ R j=1 ∧ Q j=4 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=5 ∧ T j=12 ∧ R j=4 ∧ Q j=9 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
   (u j=9 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0 ∧ carry u (j+1)=1 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1))
) ∧
  (
let q := Q;
let L := L;
let i := (i+1);
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ (
let q := Q;
let L := L;
let i := (i+1);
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
  9≤e (i+1) ∧ e (i+1)≤k+10 ∧
  (u (i+1)=4 → (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  e (i+1) = 14 ∧ carry e ((i+1)+1) = 1 ∧
  carry e (E-(i+1)) = 1 ∧ carry e (E-((i+1)+1)) ≤ 1 ∧
  carry a (i+1) ≤ 1 ∧ carry a (A-(i+1)) ≤ 1 ∧
  carry a ((i+1)+1) ≤ 1 ∧ carry a (A-((i+1)+1)) ≤ 1 ∧
  ((k = 4 ∧ a i = 4 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 1 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 1 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a i = 5 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 0 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 0 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a (i+1) = 18 ∧ carry a (A-(i+1)) = 1 ∧
      carry a ((i+1)+1) = 1 ∧ a i = 5 + 9 * carry a (i+1)))
)) ∧
  (u (i+1)=5 → (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  k=5 ∧ a i=5 ∧ carry a (i+1)=0 ∧ carry a (A-i)=0 ∧
  a (i+1)=9 ∧ carry a (A-(i+1))=1 ∧
  carry a ((i+1)+1)=0 ∧ carry a (A-((i+1)+1))=1 ∧
  e (i+1)=15 ∧ carry e ((i+1)+1)=1 ∧ carry e (E-(i+1))=1
)) ∧
  (u (i+1)=9 → (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := (i+1);
let k := (9-k);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  (
let a := a;
let e := e;
let u := u;
let A := A;
let E := E;
let L := L;
let i := i;
let k := k;
  (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  (k=4 ∨ k=5) ∧
  a i=k+9*carry a (A-i) ∧ carry a (i+1)=carry a (A-i) ∧
  e i=9 ∧ carry e (i+1)=0 ∧
  carry e (E-i)=1 ∧ carry e (E-(i+1))=1
) ∧
  carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧
  carry (nextColumns u L) (i+1)=0 ∧
  carry (nextColumns u L) (L-(i+1))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i+1)=1 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i+1))=0
) ∧ (
let q := Q;
let L := L;
let i := i;
  let s := nextColumns q L;
  let z := nextColumns s (L+1);
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0
) ∧ Q i=9

))
)) ∧
      (i+r+1<A/2 ∨
        (i+r+1=A/2 ∧ (
let f := f;
let a := a;
let e := e;
let u := u;
let F := F;
let A := A;
let E := E;
let L := L;
let i := (i+r);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase k r);
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  F=2*(i+1) ∧ A=2*(i+1)+1 ∧ E=2*(i+1)+2 ∧ L=2*(i+1)+3 ∧
  k=5 ∧ a i=14 ∧ a (i+1)=18 ∧ e (i+1)=14 ∧ e ((i+1)+1)=14 ∧
  u (i+1)=4 ∧ T (i+1)=10 ∧ R (i+1)=0 ∧ Q (i+1)=1 ∧
  u ((i+1)+1)=10 ∧ T ((i+1)+1)=0 ∧ R ((i+1)+1)=2 ∧ Q ((i+1)+1)=4 ∧
  carry u ((i+1)+1)=0 ∧ carry u (L-((i+1)+1))=1 ∧
  carry T ((i+1)+1)=1 ∧ carry T (L-((i+1)+1))=0 ∧
  carry R ((i+1)+1)=0 ∧ carry R (L-((i+1)+1))=0 ∧
  ((f i=9 ∧ f (i+1)=9 ∧ f (i-1)=5 ∧ carry f i=0 ∧ carry f (i+1)=0) ∨
   (f i=18 ∧ f (i+1)=18 ∧ f (i-1)=5 ∧ carry f i=0 ∧ carry f (i+1)=1) ∨
   (f i=18 ∧ f (i+1)=18 ∧ f (i-1)=14 ∧ carry f i=1 ∧ carry f (i+1)=1))
))) ∧
      (u (i+r+1)=4 →
        nextColumns (nextColumns (nextColumns u L) L) L (i+r+1)=9 →
        (
let f := f;
let a := a;
let e := e;
let u := u;
let F := F;
let A := A;
let E := E;
let L := L;
let i := (i+r);
let k := (P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun.alternatingPhase k r);
  let Q := nextColumns (nextColumns (nextColumns u L) L) L;
  let v := i+1;
  let j := v+1;
  v<A/2 ∧ j≤A/2 ∧ (
let a := a;
let e := e;
let A := A;
let E := E;
let i := i;
let k := k;
  e (i+1) = 14 ∧ carry e ((i+1)+1) = 1 ∧
  carry e (E-(i+1)) = 1 ∧ carry e (E-((i+1)+1)) ≤ 1 ∧
  carry a (i+1) ≤ 1 ∧ carry a (A-(i+1)) ≤ 1 ∧
  carry a ((i+1)+1) ≤ 1 ∧ carry a (A-((i+1)+1)) ≤ 1 ∧
  ((k = 4 ∧ a i = 4 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 1 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 1 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a i = 5 ∧ a (i+1) = 9 ∧
      carry a (i+1) = 0 ∧ carry a (A-i) = 0 ∧
      carry a (A-(i+1)) = 0 ∧ carry a ((i+1)+1) = 0 ∧
      carry a (A-((i+1)+1)) = 0 ∧ (i+1)+1 < A) ∨
   (k = 5 ∧ a (i+1) = 18 ∧ carry a (A-(i+1)) = 1 ∧
      carry a ((i+1)+1) = 1 ∧ a i = 5 + 9 * carry a (i+1)))
) ∧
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
  (
let u := u;
let L := L;
let j := j;
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  (u j=4 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧
    carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0 ∧
    carry u (j+1)=0 ∧ carry T (j+1)=0 ∧ carry R (j+1)=1) ∨
  (u j=5 ∧ T j=10 ∧ R j=0 ∧ Q j=1 ∧
    carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧
    carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
  (u j=5 ∧ T j=10 ∧ R j=0 ∧ Q j=2 ∧
    carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=1 ∧
    carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
  (u j=5 ∧ T j=10 ∧ R j=1 ∧ Q j=4 ∧
    carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1 ∧
    carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
  (u j=6 ∧ T j=12 ∧ R j=4 ∧ Q j=9 ∧
    carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧
    carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0) ∨
  (u j=7 ∧ T j=14 ∧ R j=9 ∧ Q j=9 ∧
    carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0 ∧
    carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=1)
) ∧ (
let e := e;
let u := u;
let E := E;
let j := j;
  u j=(e j+1)%10+4+carry e (E-j) ∧
  carry e (E-j)=(e j+carry e (E-(j+1)))/10 ∧
  carry e (j+1)=(e j+1)/10 ∧ carry e (E-(j+1))≤1 ∧
  (u j=4 → e j=9 ∧ carry e (E-j)=0 ∧
    carry e (E-(j+1))=0 ∧ carry e (j+1)=1) ∧
  (u j=5 →
    (e j=0 ∧ carry e (E-j)=0 ∧ carry e (j+1)=0) ∨
    (e j=9 ∧ carry e (E-j)=1 ∧ carry e (E-(j+1))=1 ∧ carry e (j+1)=1)) ∧
  (u j=6 →
    (e j=1 ∧ carry e (E-j)=0 ∧ carry e (j+1)=0) ∨
    (e j=10 ∧ carry e (E-j)=1 ∧ carry e (j+1)=1)) ∧
  (u j=7 →
    (e j=2 ∧ carry e (E-j)=0 ∧ carry e (j+1)=0) ∨
    (e j=11 ∧ carry e (E-j)=1 ∧ carry e (j+1)=1))
) ∧
  (j<A/2 ∨ (j=A/2 ∧ (
let f := f;
let a := a;
let e := e;
let u := u;
let F := F;
let A := A;
let E := E;
let L := L;
let j := j;
let k := k;
  let T := nextColumns u L;
  let R := nextColumns T L;
  let Q := nextColumns R L;
  F=2*j ∧ A=2*j+1 ∧ E=2*j+2 ∧ L=2*j+3 ∧
  u j=5 ∧ T j=10 ∧ R j=0 ∧ Q j=1 ∧
  carry u (j+1)=0 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0 ∧
  carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=0 ∧
  u (j+1)=0 ∧ T (j+1)=0 ∧ R (j+1)=2 ∧ Q (j+1)=4 ∧
  (e j=0 ∨ e j=9) ∧ e (j+1)=e j ∧
  ((k=4 ∧ a (j-1)=9 ∧ a j=10 ∧ carry a j=0 ∧ carry a (A-j)=1 ∧ e j=0) ∨
   (k=5 ∧ a (j-1)=9 ∧ a j=0 ∧ carry a j=0 ∧ carry a (A-j)=0 ∧ e j=9)) ∧
  (
let f := f;
let a := a;
let F := F;
let j := j;
let k := k;
  F=2*j ∧ f j=f (j-1) ∧ f (j+1)=f (j-2) ∧
  carry f (j-2)≤1 ∧
  carry f (j-1)=(f (j-2)+carry f (j-2))/10 ∧
  carry f j=(f (j-1)+carry f (j-1))/10 ∧
  carry f (j+1)=(f (j-1)+carry f j)/10 ∧
  carry f (j+2)=(f (j-2)+carry f (j+1))/10 ∧
  a j=2*((f (j-1)+carry f j)%10) ∧
  a (j-1)+10*carry f (j+2)=
    (f (j-1)+carry f (j-1))%10+f (j-2)+carry f (j+1) ∧
  a (j-1)=9 ∧
  ((k=4 ∧ a j=10 ∧ f (j-1)=5 ∧ f (j-2)=4 ∧
      carry f (j-1)=0 ∧ carry f j=0 ∧ carry f (j+1)=0 ∧ carry f (j+2)=0) ∨
   (k=4 ∧ a j=10 ∧ f (j-1)=5 ∧ f (j-2)=13 ∧
      carry f (j-1)=1 ∧ carry f j=0 ∧ carry f (j+1)=0 ∧ carry f (j+2)=1) ∨
   (k=4 ∧ a j=10 ∧ f (j-1)=14 ∧ f (j-2)=4 ∧
      carry f (j-1)=0 ∧ carry f j=1 ∧ carry f (j+1)=1 ∧ carry f (j+2)=0) ∨
   (k=4 ∧ a j=10 ∧ f (j-1)=14 ∧ f (j-2)=13 ∧
      carry f (j-1)=1 ∧ carry f j=1 ∧ carry f (j+1)=1 ∧ carry f (j+2)=1) ∨
   (k=5 ∧ a j=0 ∧ f (j-1)=0 ∧ f (j-2)=9 ∧
      carry f (j-1)=0 ∧ carry f j=0 ∧ carry f (j+1)=0 ∧ carry f (j+2)=0 ∧
      carry f (j-2)=0) ∨
   (k=5 ∧ a j=0 ∧ f (j-1)=0 ∧ f (j-2)=18 ∧
      carry f (j-1)=1 ∧ carry f j=0 ∧ carry f (j+1)=0 ∧ carry f (j+2)=1) ∨
   (k=5 ∧ a j=0 ∧ f (j-1)=9 ∧ f (j-2)=18 ∧
      carry f (j-1)=1 ∧ carry f j=1 ∧ carry f (j+1)=1 ∧ carry f (j+2)=1))
)
)))
)) := by
  exact P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFourNineFollowing.same_rows_swapped_r_four_nine_following f F a e u A E L i k ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hQg hS0 hZ0 hSmall hi0 hf hFA hfg hfa hBeforeCenter hframe

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFourNineFollowing.same_rows_swapped_r_four_nine_following
