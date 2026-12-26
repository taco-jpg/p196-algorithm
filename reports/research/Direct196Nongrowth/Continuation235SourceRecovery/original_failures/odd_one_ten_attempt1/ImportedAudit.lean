import P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine
open P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight
open P196.Direct196Nongrowth.OneLowTwoBackOddEightNineReturn
open P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor
set_option autoImplicit false

example (u : Nat → Nat) (L p : Nat) (hu : Admissible L u) (hp : p<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u p=1) (hUB : carry u (L-p)=0)
    (hTL : carry (nextColumns u L) p=0)
    (hTB : carry (nextColumns u L) (L-p)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) p=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-p)=0)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q p=9 ∨ Q p=10 ∨ Q p=11 ∨ Q p=14) :
    (let audit_OddOneTenPoint_T := nextColumns (u) (L)
  let audit_OddOneTenPoint_R := nextColumns audit_OddOneTenPoint_T (L)
  let audit_OddOneTenPoint_Q := nextColumns audit_OddOneTenPoint_R (L)
  (((((u) (p)))=4 ∧ ((audit_OddOneTenPoint_T (p)))=9 ∧ ((audit_OddOneTenPoint_R (p)))=9 ∧ ((audit_OddOneTenPoint_Q (p)))=9 ∧ ((carry (u) ((L)-((p)+1))))=0 ∧ ((carry audit_OddOneTenPoint_T ((L)-((p)+1))))=1 ∧ ((carry audit_OddOneTenPoint_R ((L)-((p)+1))))=0) ∨
  ((((u) (p)))=5 ∧ ((audit_OddOneTenPoint_T (p)))=12 ∧ ((audit_OddOneTenPoint_R (p)))=4 ∧ ((audit_OddOneTenPoint_Q (p)))=9 ∧ ((carry (u) ((L)-((p)+1))))=1 ∧ ((carry audit_OddOneTenPoint_T ((L)-((p)+1))))=0 ∧ ((carry audit_OddOneTenPoint_R ((L)-((p)+1))))=0) ∨
  ((((u) (p)))=6 ∧ ((audit_OddOneTenPoint_T (p)))=14 ∧ ((audit_OddOneTenPoint_R (p)))=9 ∧ ((audit_OddOneTenPoint_Q (p)))=9 ∧ ((carry (u) ((L)-((p)+1))))=1 ∧ ((carry audit_OddOneTenPoint_T ((L)-((p)+1))))=1 ∧ ((carry audit_OddOneTenPoint_R ((L)-((p)+1))))=0) ∨
  ((((u) (p)))=5 ∧ ((audit_OddOneTenPoint_T (p)))=12 ∧ ((audit_OddOneTenPoint_R (p)))=4 ∧ ((audit_OddOneTenPoint_Q (p)))=10 ∧ ((carry (u) ((L)-((p)+1))))=1 ∧ ((carry audit_OddOneTenPoint_T ((L)-((p)+1))))=0 ∧ ((carry audit_OddOneTenPoint_R ((L)-((p)+1))))=1) ∨
  ((((u) (p)))=5 ∧ ((audit_OddOneTenPoint_T (p)))=12 ∧ ((audit_OddOneTenPoint_R (p)))=5 ∧ ((audit_OddOneTenPoint_Q (p)))=11 ∧ ((carry (u) ((L)-((p)+1))))=1 ∧ ((carry audit_OddOneTenPoint_T ((L)-((p)+1))))=1 ∧ ((carry audit_OddOneTenPoint_R ((L)-((p)+1))))=0) ∨
  ((((u) (p)))=6 ∧ ((audit_OddOneTenPoint_T (p)))=13 ∧ ((audit_OddOneTenPoint_R (p)))=6 ∧ ((audit_OddOneTenPoint_Q (p)))=14 ∧ ((carry (u) ((L)-((p)+1))))=0 ∧ ((carry audit_OddOneTenPoint_T ((L)-((p)+1))))=0 ∧ ((carry audit_OddOneTenPoint_R ((L)-((p)+1))))=1) ∨
  ((((u) (p)))=9 ∧ ((audit_OddOneTenPoint_T (p)))=9 ∧ ((audit_OddOneTenPoint_R (p)))=9 ∧ ((audit_OddOneTenPoint_Q (p)))=9 ∧ ((carry (u) ((L)-((p)+1))))=0 ∧ ((carry audit_OddOneTenPoint_T ((L)-((p)+1))))=1 ∧ ((carry audit_OddOneTenPoint_R ((L)-((p)+1))))=0)) ∧
  carry (u) ((p)+1)=((u) (p)+1)/10 ∧ carry audit_OddOneTenPoint_T ((p)+1)=audit_OddOneTenPoint_T (p)/10 ∧
  carry audit_OddOneTenPoint_R ((p)+1)=(audit_OddOneTenPoint_R (p)+1)/10) := by
  simpa only [OddOneTenPoint,OddOneTenRows] using (P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor.actual_low_one_zero_one_back_zero_one_zero_covered u L p hu hp hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover)

example (e u : Nat → Nat) (E L p : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hp0 : 0<p) (hpE : p<E)
    (hPrevious : e (p-1)=1+9*carry e (E-(p-1)))
    (hLow : carry e p=carry e (E-(p-1)))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u p=1) (hUB : carry u (L-p)=0)
    (hTL : carry (nextColumns u L) p=0)
    (hTB : carry (nextColumns u L) (L-p)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) p=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-p)=0)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q p=9 ∨ Q p=10 ∨ Q p=11 ∨ Q p=14) :
    ((let audit_OddOneTenPoint_T := nextColumns ((u)) ((L))
  let audit_OddOneTenPoint_R := nextColumns audit_OddOneTenPoint_T ((L))
  let audit_OddOneTenPoint_Q := nextColumns audit_OddOneTenPoint_R ((L))
  ((((((u)) ((p))))=4 ∧ ((audit_OddOneTenPoint_T ((p))))=9 ∧ ((audit_OddOneTenPoint_R ((p))))=9 ∧ ((audit_OddOneTenPoint_Q ((p))))=9 ∧ ((carry ((u)) (((L))-(((p))+1))))=0 ∧ ((carry audit_OddOneTenPoint_T (((L))-(((p))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R (((L))-(((p))+1))))=0) ∨
  (((((u)) ((p))))=5 ∧ ((audit_OddOneTenPoint_T ((p))))=12 ∧ ((audit_OddOneTenPoint_R ((p))))=4 ∧ ((audit_OddOneTenPoint_Q ((p))))=9 ∧ ((carry ((u)) (((L))-(((p))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T (((L))-(((p))+1))))=0 ∧ ((carry audit_OddOneTenPoint_R (((L))-(((p))+1))))=0) ∨
  (((((u)) ((p))))=6 ∧ ((audit_OddOneTenPoint_T ((p))))=14 ∧ ((audit_OddOneTenPoint_R ((p))))=9 ∧ ((audit_OddOneTenPoint_Q ((p))))=9 ∧ ((carry ((u)) (((L))-(((p))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T (((L))-(((p))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R (((L))-(((p))+1))))=0) ∨
  (((((u)) ((p))))=5 ∧ ((audit_OddOneTenPoint_T ((p))))=12 ∧ ((audit_OddOneTenPoint_R ((p))))=4 ∧ ((audit_OddOneTenPoint_Q ((p))))=10 ∧ ((carry ((u)) (((L))-(((p))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T (((L))-(((p))+1))))=0 ∧ ((carry audit_OddOneTenPoint_R (((L))-(((p))+1))))=1) ∨
  (((((u)) ((p))))=5 ∧ ((audit_OddOneTenPoint_T ((p))))=12 ∧ ((audit_OddOneTenPoint_R ((p))))=5 ∧ ((audit_OddOneTenPoint_Q ((p))))=11 ∧ ((carry ((u)) (((L))-(((p))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T (((L))-(((p))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R (((L))-(((p))+1))))=0) ∨
  (((((u)) ((p))))=6 ∧ ((audit_OddOneTenPoint_T ((p))))=13 ∧ ((audit_OddOneTenPoint_R ((p))))=6 ∧ ((audit_OddOneTenPoint_Q ((p))))=14 ∧ ((carry ((u)) (((L))-(((p))+1))))=0 ∧ ((carry audit_OddOneTenPoint_T (((L))-(((p))+1))))=0 ∧ ((carry audit_OddOneTenPoint_R (((L))-(((p))+1))))=1) ∨
  (((((u)) ((p))))=9 ∧ ((audit_OddOneTenPoint_T ((p))))=9 ∧ ((audit_OddOneTenPoint_R ((p))))=9 ∧ ((audit_OddOneTenPoint_Q ((p))))=9 ∧ ((carry ((u)) (((L))-(((p))+1))))=0 ∧ ((carry audit_OddOneTenPoint_T (((L))-(((p))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R (((L))-(((p))+1))))=0)) ∧
  carry ((u)) (((p))+1)=(((u)) ((p))+1)/10 ∧ carry audit_OddOneTenPoint_T (((p))+1)=audit_OddOneTenPoint_T ((p))/10 ∧
  carry audit_OddOneTenPoint_R (((p))+1)=(audit_OddOneTenPoint_R ((p))+1)/10) ∧ 4≤(u) (p) ∧ (u) (p)≤9 ∧
  carry (e) ((E)-((p)-1))≤1 ∧ carry (e) ((E)-(p))≤1 ∧
  carry (e) ((E)-((p)+1))≤1 ∧ carry (e) ((p)+1)≤1 ∧
  (u) (p)+carry (e) ((E)-((p)-1))=output (e) (p)+1+carry (e) ((E)-(p)) ∧
  (e) (p)+carry (e) ((E)-(p))=((u) (p)-1)+10*carry (e) ((p)+1) ∧
  (e) (p)=((u) (p)-1)+9*carry (e) ((E)-(p)) ∧ carry (e) ((p)+1)=carry (e) ((E)-(p)) ∧
  ((u) (p)=4 → (((((e) (p)))=(3) ∧ ((carry (e) ((E)-(p))))=0 ∧ ((carry (e) ((p)+1)))=0) ∨
  ((((e) (p)))=(3)+9 ∧ ((carry (e) ((E)-(p))))=1 ∧ ((carry (e) ((p)+1)))=1))) ∧
  ((u) (p)=5 → (((((e) (p)))=(4) ∧ ((carry (e) ((E)-(p))))=0 ∧ ((carry (e) ((p)+1)))=0) ∨
  ((((e) (p)))=(4)+9 ∧ ((carry (e) ((E)-(p))))=1 ∧ ((carry (e) ((p)+1)))=1))) ∧
  ((u) (p)=6 → (((((e) (p)))=(5) ∧ ((carry (e) ((E)-(p))))=0 ∧ ((carry (e) ((p)+1)))=0) ∨
  ((((e) (p)))=(5)+9 ∧ ((carry (e) ((E)-(p))))=1 ∧ ((carry (e) ((p)+1)))=1))) ∧
  ((u) (p)=9 → (((((e) (p)))=(8) ∧ ((carry (e) ((E)-(p))))=0 ∧ ((carry (e) ((p)+1)))=0) ∨
  ((((e) (p)))=(8)+9 ∧ ((carry (e) ((E)-(p))))=1 ∧ ((carry (e) ((p)+1)))=1)))) := by
  simpa only [OddOneTenIncoming,OddOneTenPoint,OddOneTenRows,OddMatchedCases] using (P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor.physical_one_ten_same_mask_incoming e u E L p he hu hLE heg heu hp0 hpE hPrevious hLow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover)

example (e u : Nat → Nat) (E L b selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hFrame : ((e) (b)=1+9*carry (e) ((E)-(b)) ∧ carry (e) ((b)+1)=carry (e) ((E)-(b)) ∧
  carry (u) ((b)+1)=1 ∧ carry (u) ((L)-((b)+1))=0 ∧
  carry (nextColumns (u) (L)) ((b)+1)=0 ∧
  carry (nextColumns (u) (L)) ((L)-((b)+1))=1 ∧
  carry (nextColumns (nextColumns (u) (L)) (L)) ((b)+1)=1 ∧
  carry (nextColumns (nextColumns (u) (L)) (L)) ((L)-((b)+1))=0))
    (hBefore : b+1≤selected) (hSelectedE : selected<E)
    (hPrefix : ∀ j, b+1≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
    ∃ count, (let audit_OddOneTenStop_stop := ((b)+2*(count))+1
  let audit_OddOneTenStop_T := nextColumns (u) (L)
  let audit_OddOneTenStop_R := nextColumns audit_OddOneTenStop_T (L)
  let audit_OddOneTenStop_Q := nextColumns audit_OddOneTenStop_R (L)
  (((e)) (((b)+2*(count)))=1+9*carry ((e)) (((E))-(((b)+2*(count)))) ∧ carry ((e)) ((((b)+2*(count)))+1)=carry ((e)) (((E))-(((b)+2*(count)))) ∧
  carry ((u)) ((((b)+2*(count)))+1)=1 ∧ carry ((u)) (((L))-((((b)+2*(count)))+1))=0 ∧
  carry (nextColumns ((u)) ((L))) ((((b)+2*(count)))+1)=0 ∧
  carry (nextColumns ((u)) ((L))) (((L))-((((b)+2*(count)))+1))=1 ∧
  carry (nextColumns (nextColumns ((u)) ((L))) ((L))) ((((b)+2*(count)))+1)=1 ∧
  carry (nextColumns (nextColumns ((u)) ((L))) ((L))) (((L))-((((b)+2*(count)))+1))=0) ∧
  audit_OddOneTenStop_stop≤(selected) ∧ audit_OddOneTenStop_stop<(E) ∧ (u) audit_OddOneTenStop_stop≠9 ∧
  ((let audit_OddOneTenPoint_T := nextColumns (((u))) (((L)))
  let audit_OddOneTenPoint_R := nextColumns audit_OddOneTenPoint_T (((L)))
  let audit_OddOneTenPoint_Q := nextColumns audit_OddOneTenPoint_R (((L)))
  (((((((u))) ((audit_OddOneTenStop_stop))))=4 ∧ ((audit_OddOneTenPoint_T ((audit_OddOneTenStop_stop))))=9 ∧ ((audit_OddOneTenPoint_R ((audit_OddOneTenStop_stop))))=9 ∧ ((audit_OddOneTenPoint_Q ((audit_OddOneTenStop_stop))))=9 ∧ ((carry (((u))) ((((L)))-(((audit_OddOneTenStop_stop))+1))))=0 ∧ ((carry audit_OddOneTenPoint_T ((((L)))-(((audit_OddOneTenStop_stop))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R ((((L)))-(((audit_OddOneTenStop_stop))+1))))=0) ∨
  ((((((u))) ((audit_OddOneTenStop_stop))))=5 ∧ ((audit_OddOneTenPoint_T ((audit_OddOneTenStop_stop))))=12 ∧ ((audit_OddOneTenPoint_R ((audit_OddOneTenStop_stop))))=4 ∧ ((audit_OddOneTenPoint_Q ((audit_OddOneTenStop_stop))))=9 ∧ ((carry (((u))) ((((L)))-(((audit_OddOneTenStop_stop))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T ((((L)))-(((audit_OddOneTenStop_stop))+1))))=0 ∧ ((carry audit_OddOneTenPoint_R ((((L)))-(((audit_OddOneTenStop_stop))+1))))=0) ∨
  ((((((u))) ((audit_OddOneTenStop_stop))))=6 ∧ ((audit_OddOneTenPoint_T ((audit_OddOneTenStop_stop))))=14 ∧ ((audit_OddOneTenPoint_R ((audit_OddOneTenStop_stop))))=9 ∧ ((audit_OddOneTenPoint_Q ((audit_OddOneTenStop_stop))))=9 ∧ ((carry (((u))) ((((L)))-(((audit_OddOneTenStop_stop))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T ((((L)))-(((audit_OddOneTenStop_stop))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R ((((L)))-(((audit_OddOneTenStop_stop))+1))))=0) ∨
  ((((((u))) ((audit_OddOneTenStop_stop))))=5 ∧ ((audit_OddOneTenPoint_T ((audit_OddOneTenStop_stop))))=12 ∧ ((audit_OddOneTenPoint_R ((audit_OddOneTenStop_stop))))=4 ∧ ((audit_OddOneTenPoint_Q ((audit_OddOneTenStop_stop))))=10 ∧ ((carry (((u))) ((((L)))-(((audit_OddOneTenStop_stop))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T ((((L)))-(((audit_OddOneTenStop_stop))+1))))=0 ∧ ((carry audit_OddOneTenPoint_R ((((L)))-(((audit_OddOneTenStop_stop))+1))))=1) ∨
  ((((((u))) ((audit_OddOneTenStop_stop))))=5 ∧ ((audit_OddOneTenPoint_T ((audit_OddOneTenStop_stop))))=12 ∧ ((audit_OddOneTenPoint_R ((audit_OddOneTenStop_stop))))=5 ∧ ((audit_OddOneTenPoint_Q ((audit_OddOneTenStop_stop))))=11 ∧ ((carry (((u))) ((((L)))-(((audit_OddOneTenStop_stop))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T ((((L)))-(((audit_OddOneTenStop_stop))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R ((((L)))-(((audit_OddOneTenStop_stop))+1))))=0) ∨
  ((((((u))) ((audit_OddOneTenStop_stop))))=6 ∧ ((audit_OddOneTenPoint_T ((audit_OddOneTenStop_stop))))=13 ∧ ((audit_OddOneTenPoint_R ((audit_OddOneTenStop_stop))))=6 ∧ ((audit_OddOneTenPoint_Q ((audit_OddOneTenStop_stop))))=14 ∧ ((carry (((u))) ((((L)))-(((audit_OddOneTenStop_stop))+1))))=0 ∧ ((carry audit_OddOneTenPoint_T ((((L)))-(((audit_OddOneTenStop_stop))+1))))=0 ∧ ((carry audit_OddOneTenPoint_R ((((L)))-(((audit_OddOneTenStop_stop))+1))))=1) ∨
  ((((((u))) ((audit_OddOneTenStop_stop))))=9 ∧ ((audit_OddOneTenPoint_T ((audit_OddOneTenStop_stop))))=9 ∧ ((audit_OddOneTenPoint_R ((audit_OddOneTenStop_stop))))=9 ∧ ((audit_OddOneTenPoint_Q ((audit_OddOneTenStop_stop))))=9 ∧ ((carry (((u))) ((((L)))-(((audit_OddOneTenStop_stop))+1))))=0 ∧ ((carry audit_OddOneTenPoint_T ((((L)))-(((audit_OddOneTenStop_stop))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R ((((L)))-(((audit_OddOneTenStop_stop))+1))))=0)) ∧
  carry (((u))) (((audit_OddOneTenStop_stop))+1)=((((u))) ((audit_OddOneTenStop_stop))+1)/10 ∧ carry audit_OddOneTenPoint_T (((audit_OddOneTenStop_stop))+1)=audit_OddOneTenPoint_T ((audit_OddOneTenStop_stop))/10 ∧
  carry audit_OddOneTenPoint_R (((audit_OddOneTenStop_stop))+1)=(audit_OddOneTenPoint_R ((audit_OddOneTenStop_stop))+1)/10) ∧ 4≤((u)) (audit_OddOneTenStop_stop) ∧ ((u)) (audit_OddOneTenStop_stop)≤9 ∧
  carry ((e)) (((E))-((audit_OddOneTenStop_stop)-1))≤1 ∧ carry ((e)) (((E))-(audit_OddOneTenStop_stop))≤1 ∧
  carry ((e)) (((E))-((audit_OddOneTenStop_stop)+1))≤1 ∧ carry ((e)) ((audit_OddOneTenStop_stop)+1)≤1 ∧
  ((u)) (audit_OddOneTenStop_stop)+carry ((e)) (((E))-((audit_OddOneTenStop_stop)-1))=output ((e)) (audit_OddOneTenStop_stop)+1+carry ((e)) (((E))-(audit_OddOneTenStop_stop)) ∧
  ((e)) (audit_OddOneTenStop_stop)+carry ((e)) (((E))-(audit_OddOneTenStop_stop))=(((u)) (audit_OddOneTenStop_stop)-1)+10*carry ((e)) ((audit_OddOneTenStop_stop)+1) ∧
  ((e)) (audit_OddOneTenStop_stop)=(((u)) (audit_OddOneTenStop_stop)-1)+9*carry ((e)) (((E))-(audit_OddOneTenStop_stop)) ∧ carry ((e)) ((audit_OddOneTenStop_stop)+1)=carry ((e)) (((E))-(audit_OddOneTenStop_stop)) ∧
  (((u)) (audit_OddOneTenStop_stop)=4 → ((((((e)) (audit_OddOneTenStop_stop)))=(3) ∧ ((carry ((e)) (((E))-(audit_OddOneTenStop_stop))))=0 ∧ ((carry ((e)) ((audit_OddOneTenStop_stop)+1)))=0) ∨
  (((((e)) (audit_OddOneTenStop_stop)))=(3)+9 ∧ ((carry ((e)) (((E))-(audit_OddOneTenStop_stop))))=1 ∧ ((carry ((e)) ((audit_OddOneTenStop_stop)+1)))=1))) ∧
  (((u)) (audit_OddOneTenStop_stop)=5 → ((((((e)) (audit_OddOneTenStop_stop)))=(4) ∧ ((carry ((e)) (((E))-(audit_OddOneTenStop_stop))))=0 ∧ ((carry ((e)) ((audit_OddOneTenStop_stop)+1)))=0) ∨
  (((((e)) (audit_OddOneTenStop_stop)))=(4)+9 ∧ ((carry ((e)) (((E))-(audit_OddOneTenStop_stop))))=1 ∧ ((carry ((e)) ((audit_OddOneTenStop_stop)+1)))=1))) ∧
  (((u)) (audit_OddOneTenStop_stop)=6 → ((((((e)) (audit_OddOneTenStop_stop)))=(5) ∧ ((carry ((e)) (((E))-(audit_OddOneTenStop_stop))))=0 ∧ ((carry ((e)) ((audit_OddOneTenStop_stop)+1)))=0) ∨
  (((((e)) (audit_OddOneTenStop_stop)))=(5)+9 ∧ ((carry ((e)) (((E))-(audit_OddOneTenStop_stop))))=1 ∧ ((carry ((e)) ((audit_OddOneTenStop_stop)+1)))=1))) ∧
  (((u)) (audit_OddOneTenStop_stop)=9 → ((((((e)) (audit_OddOneTenStop_stop)))=(8) ∧ ((carry ((e)) (((E))-(audit_OddOneTenStop_stop))))=0 ∧ ((carry ((e)) ((audit_OddOneTenStop_stop)+1)))=0) ∨
  (((((e)) (audit_OddOneTenStop_stop)))=(8)+9 ∧ ((carry ((e)) (((E))-(audit_OddOneTenStop_stop))))=1 ∧ ((carry ((e)) ((audit_OddOneTenStop_stop)+1)))=1)))) ∧
  (∀ audit_OddOneTenStop_s, audit_OddOneTenStop_s<(count) → (((((e))) ((((b)+2*audit_OddOneTenStop_s)))=1+9*carry (((e))) ((((E)))-((((b)+2*audit_OddOneTenStop_s)))) ∧ carry (((e))) (((((b)+2*audit_OddOneTenStop_s)))+1)=carry (((e))) ((((E)))-((((b)+2*audit_OddOneTenStop_s)))) ∧
  carry (((u))) (((((b)+2*audit_OddOneTenStop_s)))+1)=1 ∧ carry (((u))) ((((L)))-(((((b)+2*audit_OddOneTenStop_s)))+1))=0 ∧
  carry (nextColumns (((u))) (((L)))) (((((b)+2*audit_OddOneTenStop_s)))+1)=0 ∧
  carry (nextColumns (((u))) (((L)))) ((((L)))-(((((b)+2*audit_OddOneTenStop_s)))+1))=1 ∧
  carry (nextColumns (nextColumns (((u))) (((L)))) (((L)))) (((((b)+2*audit_OddOneTenStop_s)))+1)=1 ∧
  carry (nextColumns (nextColumns (((u))) (((L)))) (((L)))) ((((L)))-(((((b)+2*audit_OddOneTenStop_s)))+1))=0) ∧ (((b)+2*audit_OddOneTenStop_s))+2<((selected)) ∧
  ((let audit_OddOneTenPoint_T := nextColumns ((((u)))) ((((L))))
  let audit_OddOneTenPoint_R := nextColumns audit_OddOneTenPoint_T ((((L))))
  let audit_OddOneTenPoint_Q := nextColumns audit_OddOneTenPoint_R ((((L))))
  ((((((((u)))) ((((((b)+2*audit_OddOneTenStop_s))+1)))))=4 ∧ ((audit_OddOneTenPoint_T ((((((b)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((audit_OddOneTenPoint_R ((((((b)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((audit_OddOneTenPoint_Q ((((((b)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((carry ((((u)))) (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=0 ∧ ((carry audit_OddOneTenPoint_T (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=0) ∨
  (((((((u)))) ((((((b)+2*audit_OddOneTenStop_s))+1)))))=5 ∧ ((audit_OddOneTenPoint_T ((((((b)+2*audit_OddOneTenStop_s))+1)))))=12 ∧ ((audit_OddOneTenPoint_R ((((((b)+2*audit_OddOneTenStop_s))+1)))))=4 ∧ ((audit_OddOneTenPoint_Q ((((((b)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((carry ((((u)))) (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=0 ∧ ((carry audit_OddOneTenPoint_R (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=0) ∨
  (((((((u)))) ((((((b)+2*audit_OddOneTenStop_s))+1)))))=6 ∧ ((audit_OddOneTenPoint_T ((((((b)+2*audit_OddOneTenStop_s))+1)))))=14 ∧ ((audit_OddOneTenPoint_R ((((((b)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((audit_OddOneTenPoint_Q ((((((b)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((carry ((((u)))) (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=0) ∨
  (((((((u)))) ((((((b)+2*audit_OddOneTenStop_s))+1)))))=5 ∧ ((audit_OddOneTenPoint_T ((((((b)+2*audit_OddOneTenStop_s))+1)))))=12 ∧ ((audit_OddOneTenPoint_R ((((((b)+2*audit_OddOneTenStop_s))+1)))))=4 ∧ ((audit_OddOneTenPoint_Q ((((((b)+2*audit_OddOneTenStop_s))+1)))))=10 ∧ ((carry ((((u)))) (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=0 ∧ ((carry audit_OddOneTenPoint_R (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=1) ∨
  (((((((u)))) ((((((b)+2*audit_OddOneTenStop_s))+1)))))=5 ∧ ((audit_OddOneTenPoint_T ((((((b)+2*audit_OddOneTenStop_s))+1)))))=12 ∧ ((audit_OddOneTenPoint_R ((((((b)+2*audit_OddOneTenStop_s))+1)))))=5 ∧ ((audit_OddOneTenPoint_Q ((((((b)+2*audit_OddOneTenStop_s))+1)))))=11 ∧ ((carry ((((u)))) (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=0) ∨
  (((((((u)))) ((((((b)+2*audit_OddOneTenStop_s))+1)))))=6 ∧ ((audit_OddOneTenPoint_T ((((((b)+2*audit_OddOneTenStop_s))+1)))))=13 ∧ ((audit_OddOneTenPoint_R ((((((b)+2*audit_OddOneTenStop_s))+1)))))=6 ∧ ((audit_OddOneTenPoint_Q ((((((b)+2*audit_OddOneTenStop_s))+1)))))=14 ∧ ((carry ((((u)))) (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=0 ∧ ((carry audit_OddOneTenPoint_T (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=0 ∧ ((carry audit_OddOneTenPoint_R (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=1) ∨
  (((((((u)))) ((((((b)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((audit_OddOneTenPoint_T ((((((b)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((audit_OddOneTenPoint_R ((((((b)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((audit_OddOneTenPoint_Q ((((((b)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((carry ((((u)))) (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=0 ∧ ((carry audit_OddOneTenPoint_T (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+1)))+1))))=0)) ∧
  carry ((((u)))) (((((((b)+2*audit_OddOneTenStop_s))+1)))+1)=(((((u)))) ((((((b)+2*audit_OddOneTenStop_s))+1)))+1)/10 ∧ carry audit_OddOneTenPoint_T (((((((b)+2*audit_OddOneTenStop_s))+1)))+1)=audit_OddOneTenPoint_T ((((((b)+2*audit_OddOneTenStop_s))+1)))/10 ∧
  carry audit_OddOneTenPoint_R (((((((b)+2*audit_OddOneTenStop_s))+1)))+1)=(audit_OddOneTenPoint_R ((((((b)+2*audit_OddOneTenStop_s))+1)))+1)/10) ∧ 4≤(((u))) (((((b)+2*audit_OddOneTenStop_s))+1)) ∧ (((u))) (((((b)+2*audit_OddOneTenStop_s))+1))≤9 ∧
  carry (((e))) ((((E)))-((((((b)+2*audit_OddOneTenStop_s))+1))-1))≤1 ∧ carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+1)))≤1 ∧
  carry (((e))) ((((E)))-((((((b)+2*audit_OddOneTenStop_s))+1))+1))≤1 ∧ carry (((e))) ((((((b)+2*audit_OddOneTenStop_s))+1))+1)≤1 ∧
  (((u))) (((((b)+2*audit_OddOneTenStop_s))+1))+carry (((e))) ((((E)))-((((((b)+2*audit_OddOneTenStop_s))+1))-1))=output (((e))) (((((b)+2*audit_OddOneTenStop_s))+1))+1+carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+1))) ∧
  (((e))) (((((b)+2*audit_OddOneTenStop_s))+1))+carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+1)))=((((u))) (((((b)+2*audit_OddOneTenStop_s))+1))-1)+10*carry (((e))) ((((((b)+2*audit_OddOneTenStop_s))+1))+1) ∧
  (((e))) (((((b)+2*audit_OddOneTenStop_s))+1))=((((u))) (((((b)+2*audit_OddOneTenStop_s))+1))-1)+9*carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+1))) ∧ carry (((e))) ((((((b)+2*audit_OddOneTenStop_s))+1))+1)=carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+1))) ∧
  ((((u))) (((((b)+2*audit_OddOneTenStop_s))+1))=4 → (((((((e))) (((((b)+2*audit_OddOneTenStop_s))+1))))=(3) ∧ ((carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+1)))))=0 ∧ ((carry (((e))) ((((((b)+2*audit_OddOneTenStop_s))+1))+1)))=0) ∨
  ((((((e))) (((((b)+2*audit_OddOneTenStop_s))+1))))=(3)+9 ∧ ((carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+1)))))=1 ∧ ((carry (((e))) ((((((b)+2*audit_OddOneTenStop_s))+1))+1)))=1))) ∧
  ((((u))) (((((b)+2*audit_OddOneTenStop_s))+1))=5 → (((((((e))) (((((b)+2*audit_OddOneTenStop_s))+1))))=(4) ∧ ((carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+1)))))=0 ∧ ((carry (((e))) ((((((b)+2*audit_OddOneTenStop_s))+1))+1)))=0) ∨
  ((((((e))) (((((b)+2*audit_OddOneTenStop_s))+1))))=(4)+9 ∧ ((carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+1)))))=1 ∧ ((carry (((e))) ((((((b)+2*audit_OddOneTenStop_s))+1))+1)))=1))) ∧
  ((((u))) (((((b)+2*audit_OddOneTenStop_s))+1))=6 → (((((((e))) (((((b)+2*audit_OddOneTenStop_s))+1))))=(5) ∧ ((carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+1)))))=0 ∧ ((carry (((e))) ((((((b)+2*audit_OddOneTenStop_s))+1))+1)))=0) ∨
  ((((((e))) (((((b)+2*audit_OddOneTenStop_s))+1))))=(5)+9 ∧ ((carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+1)))))=1 ∧ ((carry (((e))) ((((((b)+2*audit_OddOneTenStop_s))+1))+1)))=1))) ∧
  ((((u))) (((((b)+2*audit_OddOneTenStop_s))+1))=9 → (((((((e))) (((((b)+2*audit_OddOneTenStop_s))+1))))=(8) ∧ ((carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+1)))))=0 ∧ ((carry (((e))) ((((((b)+2*audit_OddOneTenStop_s))+1))+1)))=0) ∨
  ((((((e))) (((((b)+2*audit_OddOneTenStop_s))+1))))=(8)+9 ∧ ((carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+1)))))=1 ∧ ((carry (((e))) ((((((b)+2*audit_OddOneTenStop_s))+1))+1)))=1)))) ∧ ((u)) ((((b)+2*audit_OddOneTenStop_s))+1)=9 ∧
  ((let audit_OddOneZeroOnePoint_T := nextColumns ((((u)))) ((((L))))
  let audit_OddOneZeroOnePoint_R := nextColumns audit_OddOneZeroOnePoint_T ((((L))))
  let audit_OddOneZeroOnePoint_Q := nextColumns audit_OddOneZeroOnePoint_R ((((L))))
  ((((u)))) ((((((b)+2*audit_OddOneTenStop_s))+2)))=9 ∧ audit_OddOneZeroOnePoint_T ((((((b)+2*audit_OddOneTenStop_s))+2)))=9 ∧ audit_OddOneZeroOnePoint_R ((((((b)+2*audit_OddOneTenStop_s))+2)))=9 ∧ audit_OddOneZeroOnePoint_Q ((((((b)+2*audit_OddOneTenStop_s))+2)))=9 ∧
  carry ((((u)))) (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+2)))+1))=0 ∧ carry audit_OddOneZeroOnePoint_T (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+2)))+1))=1 ∧ carry audit_OddOneZeroOnePoint_R (((((L))))-(((((((b)+2*audit_OddOneTenStop_s))+2)))+1))=0 ∧
  carry ((((u)))) (((((((b)+2*audit_OddOneTenStop_s))+2)))+1)=1 ∧ carry audit_OddOneZeroOnePoint_T (((((((b)+2*audit_OddOneTenStop_s))+2)))+1)=0 ∧ carry audit_OddOneZeroOnePoint_R (((((((b)+2*audit_OddOneTenStop_s))+2)))+1)=1) ∧
  carry (((e))) ((((E)))-((((((b)+2*audit_OddOneTenStop_s))+2))-1))≤1 ∧ carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+2)))≤1 ∧
  carry (((e))) ((((E)))-((((((b)+2*audit_OddOneTenStop_s))+2))+1))≤1 ∧ carry (((e))) ((((((b)+2*audit_OddOneTenStop_s))+2))+1)≤1 ∧
  (((u))) (((((b)+2*audit_OddOneTenStop_s))+2))+carry (((e))) ((((E)))-((((((b)+2*audit_OddOneTenStop_s))+2))-1))=output (((e))) (((((b)+2*audit_OddOneTenStop_s))+2))+8+carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+2))) ∧
  (((e))) (((((b)+2*audit_OddOneTenStop_s))+2))+carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+2)))=1+10*carry (((e))) ((((((b)+2*audit_OddOneTenStop_s))+2))+1) ∧
  (((e))) (((((b)+2*audit_OddOneTenStop_s))+2))=1+9*carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+2))) ∧ carry (((e))) ((((((b)+2*audit_OddOneTenStop_s))+2))+1)=carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+2))) ∧
  (((((e))) (((((b)+2*audit_OddOneTenStop_s))+2))=1 ∧ carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+2)))=0 ∧ carry (((e))) ((((((b)+2*audit_OddOneTenStop_s))+2))+1)=0) ∨
    ((((e))) (((((b)+2*audit_OddOneTenStop_s))+2))=10 ∧ carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+2)))=1 ∧ carry (((e))) ((((((b)+2*audit_OddOneTenStop_s))+2))+1)=1))) ∧ ((((e))) (((((b)+2*audit_OddOneTenStop_s))+2))=1+9*carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+2))) ∧ carry (((e))) ((((((b)+2*audit_OddOneTenStop_s))+2))+1)=carry (((e))) ((((E)))-(((((b)+2*audit_OddOneTenStop_s))+2))) ∧
  carry (((u))) ((((((b)+2*audit_OddOneTenStop_s))+2))+1)=1 ∧ carry (((u))) ((((L)))-((((((b)+2*audit_OddOneTenStop_s))+2))+1))=0 ∧
  carry (nextColumns (((u))) (((L)))) ((((((b)+2*audit_OddOneTenStop_s))+2))+1)=0 ∧
  carry (nextColumns (((u))) (((L)))) ((((L)))-((((((b)+2*audit_OddOneTenStop_s))+2))+1))=1 ∧
  carry (nextColumns (nextColumns (((u))) (((L)))) (((L)))) ((((((b)+2*audit_OddOneTenStop_s))+2))+1)=1 ∧
  carry (nextColumns (nextColumns (((u))) (((L)))) (((L)))) ((((L)))-((((((b)+2*audit_OddOneTenStop_s))+2))+1))=0))) ∧
  (∀ audit_OddOneTenStop_j, (b)<audit_OddOneTenStop_j → audit_OddOneTenStop_j<audit_OddOneTenStop_stop → (let audit_OddOneZeroOnePoint_T := nextColumns ((u)) ((L))
  let audit_OddOneZeroOnePoint_R := nextColumns audit_OddOneZeroOnePoint_T ((L))
  let audit_OddOneZeroOnePoint_Q := nextColumns audit_OddOneZeroOnePoint_R ((L))
  ((u)) (audit_OddOneTenStop_j)=9 ∧ audit_OddOneZeroOnePoint_T (audit_OddOneTenStop_j)=9 ∧ audit_OddOneZeroOnePoint_R (audit_OddOneTenStop_j)=9 ∧ audit_OddOneZeroOnePoint_Q (audit_OddOneTenStop_j)=9 ∧
  carry ((u)) (((L))-((audit_OddOneTenStop_j)+1))=0 ∧ carry audit_OddOneZeroOnePoint_T (((L))-((audit_OddOneTenStop_j)+1))=1 ∧ carry audit_OddOneZeroOnePoint_R (((L))-((audit_OddOneTenStop_j)+1))=0 ∧
  carry ((u)) ((audit_OddOneTenStop_j)+1)=1 ∧ carry audit_OddOneZeroOnePoint_T ((audit_OddOneTenStop_j)+1)=0 ∧ carry audit_OddOneZeroOnePoint_R ((audit_OddOneTenStop_j)+1)=1)) ∧
  ((audit_OddOneTenStop_stop<(selected) ∧ audit_OddOneTenStop_Q audit_OddOneTenStop_stop=9 ∧
      (((((u) audit_OddOneTenStop_stop))=4 ∧ ((audit_OddOneTenStop_T audit_OddOneTenStop_stop))=9 ∧ ((audit_OddOneTenStop_R audit_OddOneTenStop_stop))=9 ∧ ((carry (u) ((L)-(audit_OddOneTenStop_stop+1))))=0 ∧ ((carry audit_OddOneTenStop_T ((L)-(audit_OddOneTenStop_stop+1))))=1 ∧ ((carry audit_OddOneTenStop_R ((L)-(audit_OddOneTenStop_stop+1))))=0) ∨
  ((((u) audit_OddOneTenStop_stop))=5 ∧ ((audit_OddOneTenStop_T audit_OddOneTenStop_stop))=12 ∧ ((audit_OddOneTenStop_R audit_OddOneTenStop_stop))=4 ∧ ((carry (u) ((L)-(audit_OddOneTenStop_stop+1))))=1 ∧ ((carry audit_OddOneTenStop_T ((L)-(audit_OddOneTenStop_stop+1))))=0 ∧ ((carry audit_OddOneTenStop_R ((L)-(audit_OddOneTenStop_stop+1))))=0) ∨
  ((((u) audit_OddOneTenStop_stop))=6 ∧ ((audit_OddOneTenStop_T audit_OddOneTenStop_stop))=14 ∧ ((audit_OddOneTenStop_R audit_OddOneTenStop_stop))=9 ∧ ((carry (u) ((L)-(audit_OddOneTenStop_stop+1))))=1 ∧ ((carry audit_OddOneTenStop_T ((L)-(audit_OddOneTenStop_stop+1))))=1 ∧ ((carry audit_OddOneTenStop_R ((L)-(audit_OddOneTenStop_stop+1))))=0))) ∨
   (audit_OddOneTenStop_stop=(selected) ∧
      (((((u) audit_OddOneTenStop_stop))=5 ∧ ((audit_OddOneTenStop_T audit_OddOneTenStop_stop))=12 ∧ ((audit_OddOneTenStop_R audit_OddOneTenStop_stop))=4 ∧ ((audit_OddOneTenStop_Q audit_OddOneTenStop_stop))=10 ∧ ((carry (u) ((L)-(audit_OddOneTenStop_stop+1))))=1 ∧ ((carry audit_OddOneTenStop_T ((L)-(audit_OddOneTenStop_stop+1))))=0 ∧ ((carry audit_OddOneTenStop_R ((L)-(audit_OddOneTenStop_stop+1))))=1) ∨
  ((((u) audit_OddOneTenStop_stop))=5 ∧ ((audit_OddOneTenStop_T audit_OddOneTenStop_stop))=12 ∧ ((audit_OddOneTenStop_R audit_OddOneTenStop_stop))=5 ∧ ((audit_OddOneTenStop_Q audit_OddOneTenStop_stop))=11 ∧ ((carry (u) ((L)-(audit_OddOneTenStop_stop+1))))=1 ∧ ((carry audit_OddOneTenStop_T ((L)-(audit_OddOneTenStop_stop+1))))=1 ∧ ((carry audit_OddOneTenStop_R ((L)-(audit_OddOneTenStop_stop+1))))=0) ∨
  ((((u) audit_OddOneTenStop_stop))=6 ∧ ((audit_OddOneTenStop_T audit_OddOneTenStop_stop))=13 ∧ ((audit_OddOneTenStop_R audit_OddOneTenStop_stop))=6 ∧ ((audit_OddOneTenStop_Q audit_OddOneTenStop_stop))=14 ∧ ((carry (u) ((L)-(audit_OddOneTenStop_stop+1))))=0 ∧ ((carry audit_OddOneTenStop_T ((L)-(audit_OddOneTenStop_stop+1))))=0 ∧ ((carry audit_OddOneTenStop_R ((L)-(audit_OddOneTenStop_stop+1))))=1))))) := by
  simpa only [OddOneTenFrame,OddOneTenStop,OddOneTenIncoming,OddOneTenPoint,OddOneTenRows,OddMatchedCases,OddOneTenPairRecord,OddEightIncoming,OddOneZeroOnePoint,OddOneTenStrictDepartures,OddOneTenSelectedDepartures] using (P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor.same_mask_paired_first_non_nine e u E L b selected he hu hLE heg heu hU0 hT0 hR0 hFrame hBefore hSelectedE hPrefix hExit)

example (e u : Nat → Nat) (E L i selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hPrevious : e (i-1)=1+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))

    (hFour : u i=4) (hBefore : i<selected) (hSelectedRoom : selected<E)
    (hPrefix : ∀ j, i≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
  ((((let j := i+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (i<selected ∧ selected<L ∧
      (∀ k, i≤k → k<selected → Q k=9) ∧
      (Q selected=10 ∨ Q selected=11 ∨ Q selected=14)) ∧
    (let audit_FourFollowing_j := (i)+1
  let audit_FourFollowing_T := nextColumns (u) (L)
  let audit_FourFollowing_R := nextColumns audit_FourFollowing_T (L)
  let audit_FourFollowing_Q := nextColumns audit_FourFollowing_R (L)
  (e) (i)=3+9*carry (e) ((E)-(i)) ∧ carry (e) audit_FourFollowing_j=carry (e) ((E)-(i)) ∧
  audit_FourFollowing_j<(E) ∧
  (((((u) audit_FourFollowing_j))=4 ∧ ((audit_FourFollowing_T audit_FourFollowing_j))=9 ∧ ((audit_FourFollowing_R audit_FourFollowing_j))=9 ∧ ((audit_FourFollowing_Q audit_FourFollowing_j))=9 ∧ ((carry (u) ((L)-(audit_FourFollowing_j+1))))=1 ∧ ((carry audit_FourFollowing_T ((L)-(audit_FourFollowing_j+1))))=1 ∧ ((carry audit_FourFollowing_R ((L)-(audit_FourFollowing_j+1))))=1) ∨
  ((((u) audit_FourFollowing_j))=7 ∧ ((audit_FourFollowing_T audit_FourFollowing_j))=14 ∧ ((audit_FourFollowing_R audit_FourFollowing_j))=9 ∧ ((audit_FourFollowing_Q audit_FourFollowing_j))=9 ∧ ((carry (u) ((L)-(audit_FourFollowing_j+1))))=0 ∧ ((carry audit_FourFollowing_T ((L)-(audit_FourFollowing_j+1))))=1 ∧ ((carry audit_FourFollowing_R ((L)-(audit_FourFollowing_j+1))))=1) ∨
  ((((u) audit_FourFollowing_j))=8 ∧ ((audit_FourFollowing_T audit_FourFollowing_j))=17 ∧ ((audit_FourFollowing_R audit_FourFollowing_j))=14 ∧ ((audit_FourFollowing_Q audit_FourFollowing_j))=9 ∧ ((carry (u) ((L)-(audit_FourFollowing_j+1))))=1 ∧ ((carry audit_FourFollowing_T ((L)-(audit_FourFollowing_j+1))))=0 ∧ ((carry audit_FourFollowing_R ((L)-(audit_FourFollowing_j+1))))=1) ∨
  ((((u) audit_FourFollowing_j))=8 ∧ ((audit_FourFollowing_T audit_FourFollowing_j))=17 ∧ ((audit_FourFollowing_R audit_FourFollowing_j))=15 ∧ ((audit_FourFollowing_Q audit_FourFollowing_j))=10 ∧ ((carry (u) ((L)-(audit_FourFollowing_j+1))))=1 ∧ ((carry audit_FourFollowing_T ((L)-(audit_FourFollowing_j+1))))=1 ∧ ((carry audit_FourFollowing_R ((L)-(audit_FourFollowing_j+1))))=0) ∨
  ((((u) audit_FourFollowing_j))=8 ∧ ((audit_FourFollowing_T audit_FourFollowing_j))=17 ∧ ((audit_FourFollowing_R audit_FourFollowing_j))=15 ∧ ((audit_FourFollowing_Q audit_FourFollowing_j))=11 ∧ ((carry (u) ((L)-(audit_FourFollowing_j+1))))=1 ∧ ((carry audit_FourFollowing_T ((L)-(audit_FourFollowing_j+1))))=1 ∧ ((carry audit_FourFollowing_R ((L)-(audit_FourFollowing_j+1))))=1) ∨
  ((((u) audit_FourFollowing_j))=9 ∧ ((audit_FourFollowing_T audit_FourFollowing_j))=18 ∧ ((audit_FourFollowing_R audit_FourFollowing_j))=17 ∧ ((audit_FourFollowing_Q audit_FourFollowing_j))=14 ∧ ((carry (u) ((L)-(audit_FourFollowing_j+1))))=0 ∧ ((carry audit_FourFollowing_T ((L)-(audit_FourFollowing_j+1))))=1 ∧ ((carry audit_FourFollowing_R ((L)-(audit_FourFollowing_j+1))))=0)) ∧
  (e) audit_FourFollowing_j=((u) audit_FourFollowing_j-3)+9*carry (e) ((E)-audit_FourFollowing_j) ∧
  carry (e) (audit_FourFollowing_j+1)=carry (e) ((E)-audit_FourFollowing_j) ∧
  carry (u) (audit_FourFollowing_j+1)=(u) audit_FourFollowing_j/10 ∧
  carry audit_FourFollowing_T (audit_FourFollowing_j+1)=audit_FourFollowing_T audit_FourFollowing_j/10 ∧ carry audit_FourFollowing_R (audit_FourFollowing_j+1)=audit_FourFollowing_R audit_FourFollowing_j/10) ∧
    ((j<selected ∧ Q j=9 ∧
        ((((u j))=4 ∧ ((T j))=9 ∧ ((R j))=9 ∧ ((carry u (L-(j+1))))=1 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=1) ∨
  (((u j))=7 ∧ ((T j))=14 ∧ ((R j))=9 ∧ ((carry u (L-(j+1))))=0 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=1) ∨
  (((u j))=8 ∧ ((T j))=17 ∧ ((R j))=14 ∧ ((carry u (L-(j+1))))=1 ∧ ((carry T (L-(j+1))))=0 ∧ ((carry R (L-(j+1))))=1))) ∨
     (j=selected ∧
        ((((u j))=8 ∧ ((T j))=17 ∧ ((R j))=15 ∧ ((Q j))=10 ∧ ((carry u (L-(j+1))))=1 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=0) ∨
  (((u j))=8 ∧ ((T j))=17 ∧ ((R j))=15 ∧ ((Q j))=11 ∧ ((carry u (L-(j+1))))=1 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=1) ∨
  (((u j))=9 ∧ ((T j))=18 ∧ ((R j))=17 ∧ ((Q j))=14 ∧ ((carry u (L-(j+1))))=0 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=0))))) ∧
  (u (i+1)=4 → (let audit_OddFourFourNineProgress_j := (i)+1
  let audit_OddFourFourNineProgress_k := audit_OddFourFourNineProgress_j+1
  let audit_OddFourFourNineProgress_T := nextColumns (u) (L)
  let audit_OddFourFourNineProgress_R := nextColumns audit_OddFourFourNineProgress_T (L)
  let audit_OddFourFourNineProgress_Q := nextColumns audit_OddFourFourNineProgress_R (L)
  audit_OddFourFourNineProgress_j<(selected) ∧ audit_OddFourFourNineProgress_k<(selected) ∧ audit_OddFourFourNineProgress_k<(E) ∧ (selected)-audit_OddFourFourNineProgress_k<(selected)-(i) ∧
  (u) audit_OddFourFourNineProgress_k≤11 ∧ (u) audit_OddFourFourNineProgress_k=9 ∧ audit_OddFourFourNineProgress_T audit_OddFourFourNineProgress_k=9 ∧ audit_OddFourFourNineProgress_R audit_OddFourFourNineProgress_k=9 ∧ audit_OddFourFourNineProgress_Q audit_OddFourFourNineProgress_k=9 ∧
  carry (u) ((L)-(audit_OddFourFourNineProgress_k+1))=1 ∧ carry audit_OddFourFourNineProgress_T ((L)-(audit_OddFourFourNineProgress_k+1))=1 ∧ carry audit_OddFourFourNineProgress_R ((L)-(audit_OddFourFourNineProgress_k+1))=1 ∧
  carry (u) (audit_OddFourFourNineProgress_k+1)=0 ∧ carry audit_OddFourFourNineProgress_T (audit_OddFourFourNineProgress_k+1)=0 ∧ carry audit_OddFourFourNineProgress_R (audit_OddFourFourNineProgress_k+1)=0 ∧
  (e) audit_OddFourFourNineProgress_j=1+9*carry (e) ((E)-audit_OddFourFourNineProgress_j) ∧ carry (e) audit_OddFourFourNineProgress_k=carry (e) ((E)-audit_OddFourFourNineProgress_j) ∧
  (e) audit_OddFourFourNineProgress_k=8+9*carry (e) ((E)-audit_OddFourFourNineProgress_k) ∧ carry (e) (audit_OddFourFourNineProgress_k+1)=carry (e) ((E)-audit_OddFourFourNineProgress_k)))) ∧
  (u (i+1)=7 → (let audit_OddSevenFollowing_j := (i)+1
  let audit_OddSevenFollowing_k := audit_OddSevenFollowing_j+1
  let audit_OddSevenFollowing_T := nextColumns (u) (L)
  let audit_OddSevenFollowing_R := nextColumns audit_OddSevenFollowing_T (L)
  let audit_OddSevenFollowing_Q := nextColumns audit_OddSevenFollowing_R (L)
  audit_OddSevenFollowing_j<(selected) ∧ audit_OddSevenFollowing_k≤(selected) ∧ audit_OddSevenFollowing_k<(E) ∧ (selected)-audit_OddSevenFollowing_k<(selected)-(i) ∧
  (u) audit_OddSevenFollowing_j=7 ∧ audit_OddSevenFollowing_T audit_OddSevenFollowing_j=14 ∧ audit_OddSevenFollowing_R audit_OddSevenFollowing_j=9 ∧ audit_OddSevenFollowing_Q audit_OddSevenFollowing_j=9 ∧
  carry (u) audit_OddSevenFollowing_k=0 ∧ carry audit_OddSevenFollowing_T audit_OddSevenFollowing_k=1 ∧ carry audit_OddSevenFollowing_R audit_OddSevenFollowing_k=0 ∧
  carry (u) ((L)-audit_OddSevenFollowing_k)=0 ∧ carry audit_OddSevenFollowing_T ((L)-audit_OddSevenFollowing_k)=1 ∧ carry audit_OddSevenFollowing_R ((L)-audit_OddSevenFollowing_k)=1 ∧
  (e) audit_OddSevenFollowing_j=4+9*carry (e) ((E)-audit_OddSevenFollowing_j) ∧ carry (e) audit_OddSevenFollowing_k=carry (e) ((E)-audit_OddSevenFollowing_j) ∧
  7≤(u) audit_OddSevenFollowing_k ∧ (u) audit_OddSevenFollowing_k≤9 ∧ (let audit_OddSevenPoint_T := nextColumns ((u)) ((L))
  let audit_OddSevenPoint_R := nextColumns audit_OddSevenPoint_T ((L))
  let audit_OddSevenPoint_Q := nextColumns audit_OddSevenPoint_R ((L))
  ((((((u)) (audit_OddSevenFollowing_k)))=7 ∧ ((audit_OddSevenPoint_T (audit_OddSevenFollowing_k)))=14 ∧ ((audit_OddSevenPoint_R (audit_OddSevenFollowing_k)))=9 ∧ ((audit_OddSevenPoint_Q (audit_OddSevenFollowing_k)))=9 ∧ ((carry ((u)) (((L))-((audit_OddSevenFollowing_k)+1))))=0 ∧ ((carry audit_OddSevenPoint_T (((L))-((audit_OddSevenFollowing_k)+1))))=0 ∧ ((carry audit_OddSevenPoint_R (((L))-((audit_OddSevenFollowing_k)+1))))=1) ∨
  (((((u)) (audit_OddSevenFollowing_k)))=8 ∧ ((audit_OddSevenPoint_T (audit_OddSevenFollowing_k)))=16 ∧ ((audit_OddSevenPoint_R (audit_OddSevenFollowing_k)))=14 ∧ ((audit_OddSevenPoint_Q (audit_OddSevenFollowing_k)))=9 ∧ ((carry ((u)) (((L))-((audit_OddSevenFollowing_k)+1))))=0 ∧ ((carry audit_OddSevenPoint_T (((L))-((audit_OddSevenFollowing_k)+1))))=1 ∧ ((carry audit_OddSevenPoint_R (((L))-((audit_OddSevenFollowing_k)+1))))=1) ∨
  (((((u)) (audit_OddSevenFollowing_k)))=8 ∧ ((audit_OddSevenPoint_T (audit_OddSevenFollowing_k)))=17 ∧ ((audit_OddSevenPoint_R (audit_OddSevenFollowing_k)))=15 ∧ ((audit_OddSevenPoint_Q (audit_OddSevenFollowing_k)))=10 ∧ ((carry ((u)) (((L))-((audit_OddSevenFollowing_k)+1))))=1 ∧ ((carry audit_OddSevenPoint_T (((L))-((audit_OddSevenFollowing_k)+1))))=0 ∧ ((carry audit_OddSevenPoint_R (((L))-((audit_OddSevenFollowing_k)+1))))=0) ∨
  (((((u)) (audit_OddSevenFollowing_k)))=8 ∧ ((audit_OddSevenPoint_T (audit_OddSevenFollowing_k)))=17 ∧ ((audit_OddSevenPoint_R (audit_OddSevenFollowing_k)))=15 ∧ ((audit_OddSevenPoint_Q (audit_OddSevenFollowing_k)))=11 ∧ ((carry ((u)) (((L))-((audit_OddSevenFollowing_k)+1))))=1 ∧ ((carry audit_OddSevenPoint_T (((L))-((audit_OddSevenFollowing_k)+1))))=0 ∧ ((carry audit_OddSevenPoint_R (((L))-((audit_OddSevenFollowing_k)+1))))=1) ∨
  (((((u)) (audit_OddSevenFollowing_k)))=9 ∧ ((audit_OddSevenPoint_T (audit_OddSevenFollowing_k)))=18 ∧ ((audit_OddSevenPoint_R (audit_OddSevenFollowing_k)))=17 ∧ ((audit_OddSevenPoint_Q (audit_OddSevenFollowing_k)))=14 ∧ ((carry ((u)) (((L))-((audit_OddSevenFollowing_k)+1))))=0 ∧ ((carry audit_OddSevenPoint_T (((L))-((audit_OddSevenFollowing_k)+1))))=0 ∧ ((carry audit_OddSevenPoint_R (((L))-((audit_OddSevenFollowing_k)+1))))=0)) ∧
  carry ((u)) ((audit_OddSevenFollowing_k)+1)=((u)) (audit_OddSevenFollowing_k)/10 ∧
  carry audit_OddSevenPoint_T ((audit_OddSevenFollowing_k)+1)=(audit_OddSevenPoint_T (audit_OddSevenFollowing_k)+1)/10 ∧ carry audit_OddSevenPoint_R ((audit_OddSevenFollowing_k)+1)=audit_OddSevenPoint_R (audit_OddSevenFollowing_k)/10) ∧
  (e) audit_OddSevenFollowing_k=((u) audit_OddSevenFollowing_k-4)+9*carry (e) ((E)-audit_OddSevenFollowing_k) ∧ carry (e) (audit_OddSevenFollowing_k+1)=carry (e) ((E)-audit_OddSevenFollowing_k) ∧
  ((audit_OddSevenFollowing_k<(selected) ∧ audit_OddSevenFollowing_Q audit_OddSevenFollowing_k=9 ∧ ((u) audit_OddSevenFollowing_k=7 ∨ (u) audit_OddSevenFollowing_k=8)) ∨
    (audit_OddSevenFollowing_k=(selected) ∧
      (((u) audit_OddSevenFollowing_k=8 ∧ audit_OddSevenFollowing_Q audit_OddSevenFollowing_k=10) ∨ ((u) audit_OddSevenFollowing_k=8 ∧ audit_OddSevenFollowing_Q audit_OddSevenFollowing_k=11) ∨ ((u) audit_OddSevenFollowing_k=9 ∧ audit_OddSevenFollowing_Q audit_OddSevenFollowing_k=14)))))) ∧
  (i+1<selected → u (i+1)=8 → (let audit_OddEightFollowing_j := (i)+1
  let audit_OddEightFollowing_k := audit_OddEightFollowing_j+1
  let audit_OddEightFollowing_T := nextColumns (u) (L)
  let audit_OddEightFollowing_R := nextColumns audit_OddEightFollowing_T (L)
  let audit_OddEightFollowing_Q := nextColumns audit_OddEightFollowing_R (L)
  audit_OddEightFollowing_j<(selected) ∧ audit_OddEightFollowing_k≤(selected) ∧ audit_OddEightFollowing_k<(E) ∧ (selected)-audit_OddEightFollowing_k<(selected)-(i) ∧
  (u) audit_OddEightFollowing_j=8 ∧ audit_OddEightFollowing_T audit_OddEightFollowing_j=17 ∧ audit_OddEightFollowing_R audit_OddEightFollowing_j=14 ∧ audit_OddEightFollowing_Q audit_OddEightFollowing_j=9 ∧
  carry (u) audit_OddEightFollowing_k=0 ∧ carry audit_OddEightFollowing_T audit_OddEightFollowing_k=1 ∧ carry audit_OddEightFollowing_R audit_OddEightFollowing_k=1 ∧
  carry (u) ((L)-audit_OddEightFollowing_k)=1 ∧ carry audit_OddEightFollowing_T ((L)-audit_OddEightFollowing_k)=0 ∧ carry audit_OddEightFollowing_R ((L)-audit_OddEightFollowing_k)=1 ∧
  (e) audit_OddEightFollowing_j=5+9*carry (e) ((E)-audit_OddEightFollowing_j) ∧ carry (e) audit_OddEightFollowing_k=carry (e) ((E)-audit_OddEightFollowing_j) ∧
  (u) audit_OddEightFollowing_k=13 ∧ (let audit_OddEightPoint_T := nextColumns ((u)) ((L))
  let audit_OddEightPoint_R := nextColumns audit_OddEightPoint_T ((L))
  let audit_OddEightPoint_Q := nextColumns audit_OddEightPoint_R ((L))
  ((((((u)) (audit_OddEightFollowing_k)))=13 ∧ ((audit_OddEightPoint_T (audit_OddEightFollowing_k)))=6 ∧ ((audit_OddEightPoint_R (audit_OddEightFollowing_k)))=14 ∧ ((audit_OddEightPoint_Q (audit_OddEightFollowing_k)))=9 ∧ ((carry ((u)) (((L))-((audit_OddEightFollowing_k)+1))))=0 ∧ ((carry audit_OddEightPoint_T (((L))-((audit_OddEightFollowing_k)+1))))=1 ∧ ((carry audit_OddEightPoint_R (((L))-((audit_OddEightFollowing_k)+1))))=0) ∨
  (((((u)) (audit_OddEightFollowing_k)))=13 ∧ ((audit_OddEightPoint_T (audit_OddEightFollowing_k)))=6 ∧ ((audit_OddEightPoint_R (audit_OddEightFollowing_k)))=14 ∧ ((audit_OddEightPoint_Q (audit_OddEightFollowing_k)))=10 ∧ ((carry ((u)) (((L))-((audit_OddEightFollowing_k)+1))))=0 ∧ ((carry audit_OddEightPoint_T (((L))-((audit_OddEightFollowing_k)+1))))=1 ∧ ((carry audit_OddEightPoint_R (((L))-((audit_OddEightFollowing_k)+1))))=1) ∨
  (((((u)) (audit_OddEightFollowing_k)))=13 ∧ ((audit_OddEightPoint_T (audit_OddEightFollowing_k)))=7 ∧ ((audit_OddEightPoint_R (audit_OddEightFollowing_k)))=15 ∧ ((audit_OddEightPoint_Q (audit_OddEightFollowing_k)))=11 ∧ ((carry ((u)) (((L))-((audit_OddEightFollowing_k)+1))))=1 ∧ ((carry audit_OddEightPoint_T (((L))-((audit_OddEightFollowing_k)+1))))=0 ∧ ((carry audit_OddEightPoint_R (((L))-((audit_OddEightFollowing_k)+1))))=0) ∨
  (((((u)) (audit_OddEightFollowing_k)))=13 ∧ ((audit_OddEightPoint_T (audit_OddEightFollowing_k)))=7 ∧ ((audit_OddEightPoint_R (audit_OddEightFollowing_k)))=16 ∧ ((audit_OddEightPoint_Q (audit_OddEightFollowing_k)))=14 ∧ ((carry ((u)) (((L))-((audit_OddEightFollowing_k)+1))))=1 ∧ ((carry audit_OddEightPoint_T (((L))-((audit_OddEightFollowing_k)+1))))=1 ∧ ((carry audit_OddEightPoint_R (((L))-((audit_OddEightFollowing_k)+1))))=1)) ∧
  carry ((u)) ((audit_OddEightFollowing_k)+1)=((u)) (audit_OddEightFollowing_k)/10 ∧
  carry audit_OddEightPoint_T ((audit_OddEightFollowing_k)+1)=(audit_OddEightPoint_T (audit_OddEightFollowing_k)+1)/10 ∧ carry audit_OddEightPoint_R ((audit_OddEightFollowing_k)+1)=(audit_OddEightPoint_R (audit_OddEightFollowing_k)+1)/10) ∧
  (e) audit_OddEightFollowing_k=8+9*carry (e) ((E)-audit_OddEightFollowing_k) ∧ carry (e) (audit_OddEightFollowing_k+1)=carry (e) ((E)-audit_OddEightFollowing_k) ∧
  (((e) audit_OddEightFollowing_k=8 ∧ carry (e) ((E)-audit_OddEightFollowing_k)=0 ∧ carry (e) (audit_OddEightFollowing_k+1)=0) ∨
    ((e) audit_OddEightFollowing_k=17 ∧ carry (e) ((E)-audit_OddEightFollowing_k)=1 ∧ carry (e) (audit_OddEightFollowing_k+1)=1)) ∧
  ((audit_OddEightFollowing_k<(selected) ∧ audit_OddEightFollowing_Q audit_OddEightFollowing_k=9) ∨
    (audit_OddEightFollowing_k=(selected) ∧ (audit_OddEightFollowing_Q audit_OddEightFollowing_k=10 ∨ audit_OddEightFollowing_Q audit_OddEightFollowing_k=11 ∨ audit_OddEightFollowing_Q audit_OddEightFollowing_k=14)))))) ∧
  (u (i+1)=8 → i+2<selected → (let audit_OddEightNineProgress_j := (i)+1
  let audit_OddEightNineProgress_k := audit_OddEightNineProgress_j+1
  let audit_OddEightNineProgress_m := audit_OddEightNineProgress_k+1
  let audit_OddEightNineProgress_T := nextColumns (u) (L)
  let audit_OddEightNineProgress_R := nextColumns audit_OddEightNineProgress_T (L)
  let audit_OddEightNineProgress_Q := nextColumns audit_OddEightNineProgress_R (L)
  (let audit_OddEightFollowing_j := ((i))+1
  let audit_OddEightFollowing_k := audit_OddEightFollowing_j+1
  let audit_OddEightFollowing_T := nextColumns ((u)) ((L))
  let audit_OddEightFollowing_R := nextColumns audit_OddEightFollowing_T ((L))
  let audit_OddEightFollowing_Q := nextColumns audit_OddEightFollowing_R ((L))
  audit_OddEightFollowing_j<((selected)) ∧ audit_OddEightFollowing_k≤((selected)) ∧ audit_OddEightFollowing_k<((E)) ∧ ((selected))-audit_OddEightFollowing_k<((selected))-((i)) ∧
  ((u)) audit_OddEightFollowing_j=8 ∧ audit_OddEightFollowing_T audit_OddEightFollowing_j=17 ∧ audit_OddEightFollowing_R audit_OddEightFollowing_j=14 ∧ audit_OddEightFollowing_Q audit_OddEightFollowing_j=9 ∧
  carry ((u)) audit_OddEightFollowing_k=0 ∧ carry audit_OddEightFollowing_T audit_OddEightFollowing_k=1 ∧ carry audit_OddEightFollowing_R audit_OddEightFollowing_k=1 ∧
  carry ((u)) (((L))-audit_OddEightFollowing_k)=1 ∧ carry audit_OddEightFollowing_T (((L))-audit_OddEightFollowing_k)=0 ∧ carry audit_OddEightFollowing_R (((L))-audit_OddEightFollowing_k)=1 ∧
  ((e)) audit_OddEightFollowing_j=5+9*carry ((e)) (((E))-audit_OddEightFollowing_j) ∧ carry ((e)) audit_OddEightFollowing_k=carry ((e)) (((E))-audit_OddEightFollowing_j) ∧
  ((u)) audit_OddEightFollowing_k=13 ∧ (let audit_OddEightPoint_T := nextColumns (((u))) (((L)))
  let audit_OddEightPoint_R := nextColumns audit_OddEightPoint_T (((L)))
  let audit_OddEightPoint_Q := nextColumns audit_OddEightPoint_R (((L)))
  (((((((u))) (audit_OddEightFollowing_k)))=13 ∧ ((audit_OddEightPoint_T (audit_OddEightFollowing_k)))=6 ∧ ((audit_OddEightPoint_R (audit_OddEightFollowing_k)))=14 ∧ ((audit_OddEightPoint_Q (audit_OddEightFollowing_k)))=9 ∧ ((carry (((u))) ((((L)))-((audit_OddEightFollowing_k)+1))))=0 ∧ ((carry audit_OddEightPoint_T ((((L)))-((audit_OddEightFollowing_k)+1))))=1 ∧ ((carry audit_OddEightPoint_R ((((L)))-((audit_OddEightFollowing_k)+1))))=0) ∨
  ((((((u))) (audit_OddEightFollowing_k)))=13 ∧ ((audit_OddEightPoint_T (audit_OddEightFollowing_k)))=6 ∧ ((audit_OddEightPoint_R (audit_OddEightFollowing_k)))=14 ∧ ((audit_OddEightPoint_Q (audit_OddEightFollowing_k)))=10 ∧ ((carry (((u))) ((((L)))-((audit_OddEightFollowing_k)+1))))=0 ∧ ((carry audit_OddEightPoint_T ((((L)))-((audit_OddEightFollowing_k)+1))))=1 ∧ ((carry audit_OddEightPoint_R ((((L)))-((audit_OddEightFollowing_k)+1))))=1) ∨
  ((((((u))) (audit_OddEightFollowing_k)))=13 ∧ ((audit_OddEightPoint_T (audit_OddEightFollowing_k)))=7 ∧ ((audit_OddEightPoint_R (audit_OddEightFollowing_k)))=15 ∧ ((audit_OddEightPoint_Q (audit_OddEightFollowing_k)))=11 ∧ ((carry (((u))) ((((L)))-((audit_OddEightFollowing_k)+1))))=1 ∧ ((carry audit_OddEightPoint_T ((((L)))-((audit_OddEightFollowing_k)+1))))=0 ∧ ((carry audit_OddEightPoint_R ((((L)))-((audit_OddEightFollowing_k)+1))))=0) ∨
  ((((((u))) (audit_OddEightFollowing_k)))=13 ∧ ((audit_OddEightPoint_T (audit_OddEightFollowing_k)))=7 ∧ ((audit_OddEightPoint_R (audit_OddEightFollowing_k)))=16 ∧ ((audit_OddEightPoint_Q (audit_OddEightFollowing_k)))=14 ∧ ((carry (((u))) ((((L)))-((audit_OddEightFollowing_k)+1))))=1 ∧ ((carry audit_OddEightPoint_T ((((L)))-((audit_OddEightFollowing_k)+1))))=1 ∧ ((carry audit_OddEightPoint_R ((((L)))-((audit_OddEightFollowing_k)+1))))=1)) ∧
  carry (((u))) ((audit_OddEightFollowing_k)+1)=(((u))) (audit_OddEightFollowing_k)/10 ∧
  carry audit_OddEightPoint_T ((audit_OddEightFollowing_k)+1)=(audit_OddEightPoint_T (audit_OddEightFollowing_k)+1)/10 ∧ carry audit_OddEightPoint_R ((audit_OddEightFollowing_k)+1)=(audit_OddEightPoint_R (audit_OddEightFollowing_k)+1)/10) ∧
  ((e)) audit_OddEightFollowing_k=8+9*carry ((e)) (((E))-audit_OddEightFollowing_k) ∧ carry ((e)) (audit_OddEightFollowing_k+1)=carry ((e)) (((E))-audit_OddEightFollowing_k) ∧
  ((((e)) audit_OddEightFollowing_k=8 ∧ carry ((e)) (((E))-audit_OddEightFollowing_k)=0 ∧ carry ((e)) (audit_OddEightFollowing_k+1)=0) ∨
    (((e)) audit_OddEightFollowing_k=17 ∧ carry ((e)) (((E))-audit_OddEightFollowing_k)=1 ∧ carry ((e)) (audit_OddEightFollowing_k+1)=1)) ∧
  ((audit_OddEightFollowing_k<((selected)) ∧ audit_OddEightFollowing_Q audit_OddEightFollowing_k=9) ∨
    (audit_OddEightFollowing_k=((selected)) ∧ (audit_OddEightFollowing_Q audit_OddEightFollowing_k=10 ∨ audit_OddEightFollowing_Q audit_OddEightFollowing_k=11 ∨ audit_OddEightFollowing_Q audit_OddEightFollowing_k=14)))) ∧
  audit_OddEightNineProgress_k<(selected) ∧ audit_OddEightNineProgress_m≤(selected) ∧ audit_OddEightNineProgress_m<(E) ∧ audit_OddEightNineProgress_m<(selected) ∧
  audit_OddEightNineProgress_m+1≤(selected) ∧ audit_OddEightNineProgress_m+1<(E) ∧
  (selected)-audit_OddEightNineProgress_m<(selected)-(i) ∧
  (u) audit_OddEightNineProgress_k=13 ∧ audit_OddEightNineProgress_T audit_OddEightNineProgress_k=6 ∧ audit_OddEightNineProgress_R audit_OddEightNineProgress_k=14 ∧ audit_OddEightNineProgress_Q audit_OddEightNineProgress_k=9 ∧
  carry (u) audit_OddEightNineProgress_m=1 ∧ carry audit_OddEightNineProgress_T audit_OddEightNineProgress_m=0 ∧ carry audit_OddEightNineProgress_R audit_OddEightNineProgress_m=1 ∧
  carry (u) ((L)-audit_OddEightNineProgress_m)=0 ∧ carry audit_OddEightNineProgress_T ((L)-audit_OddEightNineProgress_m)=1 ∧ carry audit_OddEightNineProgress_R ((L)-audit_OddEightNineProgress_m)=0 ∧
  (e) audit_OddEightNineProgress_k=8+9*carry (e) ((E)-audit_OddEightNineProgress_k) ∧ carry (e) audit_OddEightNineProgress_m=carry (e) ((E)-audit_OddEightNineProgress_k) ∧
  ((let audit_OddOneZeroOnePoint_T := nextColumns (((u))) (((L)))
  let audit_OddOneZeroOnePoint_R := nextColumns audit_OddOneZeroOnePoint_T (((L)))
  let audit_OddOneZeroOnePoint_Q := nextColumns audit_OddOneZeroOnePoint_R (((L)))
  (((u))) ((audit_OddEightNineProgress_m))=9 ∧ audit_OddOneZeroOnePoint_T ((audit_OddEightNineProgress_m))=9 ∧ audit_OddOneZeroOnePoint_R ((audit_OddEightNineProgress_m))=9 ∧ audit_OddOneZeroOnePoint_Q ((audit_OddEightNineProgress_m))=9 ∧
  carry (((u))) ((((L)))-(((audit_OddEightNineProgress_m))+1))=0 ∧ carry audit_OddOneZeroOnePoint_T ((((L)))-(((audit_OddEightNineProgress_m))+1))=1 ∧ carry audit_OddOneZeroOnePoint_R ((((L)))-(((audit_OddEightNineProgress_m))+1))=0 ∧
  carry (((u))) (((audit_OddEightNineProgress_m))+1)=1 ∧ carry audit_OddOneZeroOnePoint_T (((audit_OddEightNineProgress_m))+1)=0 ∧ carry audit_OddOneZeroOnePoint_R (((audit_OddEightNineProgress_m))+1)=1) ∧
  carry ((e)) (((E))-((audit_OddEightNineProgress_m)-1))≤1 ∧ carry ((e)) (((E))-(audit_OddEightNineProgress_m))≤1 ∧
  carry ((e)) (((E))-((audit_OddEightNineProgress_m)+1))≤1 ∧ carry ((e)) ((audit_OddEightNineProgress_m)+1)≤1 ∧
  ((u)) (audit_OddEightNineProgress_m)+carry ((e)) (((E))-((audit_OddEightNineProgress_m)-1))=output ((e)) (audit_OddEightNineProgress_m)+8+carry ((e)) (((E))-(audit_OddEightNineProgress_m)) ∧
  ((e)) (audit_OddEightNineProgress_m)+carry ((e)) (((E))-(audit_OddEightNineProgress_m))=1+10*carry ((e)) ((audit_OddEightNineProgress_m)+1) ∧
  ((e)) (audit_OddEightNineProgress_m)=1+9*carry ((e)) (((E))-(audit_OddEightNineProgress_m)) ∧ carry ((e)) ((audit_OddEightNineProgress_m)+1)=carry ((e)) (((E))-(audit_OddEightNineProgress_m)) ∧
  ((((e)) (audit_OddEightNineProgress_m)=1 ∧ carry ((e)) (((E))-(audit_OddEightNineProgress_m))=0 ∧ carry ((e)) ((audit_OddEightNineProgress_m)+1)=0) ∨
    (((e)) (audit_OddEightNineProgress_m)=10 ∧ carry ((e)) (((E))-(audit_OddEightNineProgress_m))=1 ∧ carry ((e)) ((audit_OddEightNineProgress_m)+1)=1))) ∧ (((e)) (audit_OddEightNineProgress_m)=1+9*carry ((e)) (((E))-(audit_OddEightNineProgress_m)) ∧ carry ((e)) ((audit_OddEightNineProgress_m)+1)=carry ((e)) (((E))-(audit_OddEightNineProgress_m)) ∧
  carry ((u)) ((audit_OddEightNineProgress_m)+1)=1 ∧ carry ((u)) (((L))-((audit_OddEightNineProgress_m)+1))=0 ∧
  carry (nextColumns ((u)) ((L))) ((audit_OddEightNineProgress_m)+1)=0 ∧
  carry (nextColumns ((u)) ((L))) (((L))-((audit_OddEightNineProgress_m)+1))=1 ∧
  carry (nextColumns (nextColumns ((u)) ((L))) ((L))) ((audit_OddEightNineProgress_m)+1)=1 ∧
  carry (nextColumns (nextColumns ((u)) ((L))) ((L))) (((L))-((audit_OddEightNineProgress_m)+1))=0)))) ∧
  (u (i+1)=8 → i+2<selected → (let audit_OddOneTenCorridor_m := (((i)+1)+1)+1
  (let audit_OddEightNineProgress_j := ((i))+1
  let audit_OddEightNineProgress_k := audit_OddEightNineProgress_j+1
  let audit_OddEightNineProgress_m := audit_OddEightNineProgress_k+1
  let audit_OddEightNineProgress_T := nextColumns ((u)) ((L))
  let audit_OddEightNineProgress_R := nextColumns audit_OddEightNineProgress_T ((L))
  let audit_OddEightNineProgress_Q := nextColumns audit_OddEightNineProgress_R ((L))
  (let audit_OddEightFollowing_j := (((i)))+1
  let audit_OddEightFollowing_k := audit_OddEightFollowing_j+1
  let audit_OddEightFollowing_T := nextColumns (((u))) (((L)))
  let audit_OddEightFollowing_R := nextColumns audit_OddEightFollowing_T (((L)))
  let audit_OddEightFollowing_Q := nextColumns audit_OddEightFollowing_R (((L)))
  audit_OddEightFollowing_j<(((selected))) ∧ audit_OddEightFollowing_k≤(((selected))) ∧ audit_OddEightFollowing_k<(((E))) ∧ (((selected)))-audit_OddEightFollowing_k<(((selected)))-(((i))) ∧
  (((u))) audit_OddEightFollowing_j=8 ∧ audit_OddEightFollowing_T audit_OddEightFollowing_j=17 ∧ audit_OddEightFollowing_R audit_OddEightFollowing_j=14 ∧ audit_OddEightFollowing_Q audit_OddEightFollowing_j=9 ∧
  carry (((u))) audit_OddEightFollowing_k=0 ∧ carry audit_OddEightFollowing_T audit_OddEightFollowing_k=1 ∧ carry audit_OddEightFollowing_R audit_OddEightFollowing_k=1 ∧
  carry (((u))) ((((L)))-audit_OddEightFollowing_k)=1 ∧ carry audit_OddEightFollowing_T ((((L)))-audit_OddEightFollowing_k)=0 ∧ carry audit_OddEightFollowing_R ((((L)))-audit_OddEightFollowing_k)=1 ∧
  (((e))) audit_OddEightFollowing_j=5+9*carry (((e))) ((((E)))-audit_OddEightFollowing_j) ∧ carry (((e))) audit_OddEightFollowing_k=carry (((e))) ((((E)))-audit_OddEightFollowing_j) ∧
  (((u))) audit_OddEightFollowing_k=13 ∧ (let audit_OddEightPoint_T := nextColumns ((((u)))) ((((L))))
  let audit_OddEightPoint_R := nextColumns audit_OddEightPoint_T ((((L))))
  let audit_OddEightPoint_Q := nextColumns audit_OddEightPoint_R ((((L))))
  ((((((((u)))) (audit_OddEightFollowing_k)))=13 ∧ ((audit_OddEightPoint_T (audit_OddEightFollowing_k)))=6 ∧ ((audit_OddEightPoint_R (audit_OddEightFollowing_k)))=14 ∧ ((audit_OddEightPoint_Q (audit_OddEightFollowing_k)))=9 ∧ ((carry ((((u)))) (((((L))))-((audit_OddEightFollowing_k)+1))))=0 ∧ ((carry audit_OddEightPoint_T (((((L))))-((audit_OddEightFollowing_k)+1))))=1 ∧ ((carry audit_OddEightPoint_R (((((L))))-((audit_OddEightFollowing_k)+1))))=0) ∨
  (((((((u)))) (audit_OddEightFollowing_k)))=13 ∧ ((audit_OddEightPoint_T (audit_OddEightFollowing_k)))=6 ∧ ((audit_OddEightPoint_R (audit_OddEightFollowing_k)))=14 ∧ ((audit_OddEightPoint_Q (audit_OddEightFollowing_k)))=10 ∧ ((carry ((((u)))) (((((L))))-((audit_OddEightFollowing_k)+1))))=0 ∧ ((carry audit_OddEightPoint_T (((((L))))-((audit_OddEightFollowing_k)+1))))=1 ∧ ((carry audit_OddEightPoint_R (((((L))))-((audit_OddEightFollowing_k)+1))))=1) ∨
  (((((((u)))) (audit_OddEightFollowing_k)))=13 ∧ ((audit_OddEightPoint_T (audit_OddEightFollowing_k)))=7 ∧ ((audit_OddEightPoint_R (audit_OddEightFollowing_k)))=15 ∧ ((audit_OddEightPoint_Q (audit_OddEightFollowing_k)))=11 ∧ ((carry ((((u)))) (((((L))))-((audit_OddEightFollowing_k)+1))))=1 ∧ ((carry audit_OddEightPoint_T (((((L))))-((audit_OddEightFollowing_k)+1))))=0 ∧ ((carry audit_OddEightPoint_R (((((L))))-((audit_OddEightFollowing_k)+1))))=0) ∨
  (((((((u)))) (audit_OddEightFollowing_k)))=13 ∧ ((audit_OddEightPoint_T (audit_OddEightFollowing_k)))=7 ∧ ((audit_OddEightPoint_R (audit_OddEightFollowing_k)))=16 ∧ ((audit_OddEightPoint_Q (audit_OddEightFollowing_k)))=14 ∧ ((carry ((((u)))) (((((L))))-((audit_OddEightFollowing_k)+1))))=1 ∧ ((carry audit_OddEightPoint_T (((((L))))-((audit_OddEightFollowing_k)+1))))=1 ∧ ((carry audit_OddEightPoint_R (((((L))))-((audit_OddEightFollowing_k)+1))))=1)) ∧
  carry ((((u)))) ((audit_OddEightFollowing_k)+1)=((((u)))) (audit_OddEightFollowing_k)/10 ∧
  carry audit_OddEightPoint_T ((audit_OddEightFollowing_k)+1)=(audit_OddEightPoint_T (audit_OddEightFollowing_k)+1)/10 ∧ carry audit_OddEightPoint_R ((audit_OddEightFollowing_k)+1)=(audit_OddEightPoint_R (audit_OddEightFollowing_k)+1)/10) ∧
  (((e))) audit_OddEightFollowing_k=8+9*carry (((e))) ((((E)))-audit_OddEightFollowing_k) ∧ carry (((e))) (audit_OddEightFollowing_k+1)=carry (((e))) ((((E)))-audit_OddEightFollowing_k) ∧
  (((((e))) audit_OddEightFollowing_k=8 ∧ carry (((e))) ((((E)))-audit_OddEightFollowing_k)=0 ∧ carry (((e))) (audit_OddEightFollowing_k+1)=0) ∨
    ((((e))) audit_OddEightFollowing_k=17 ∧ carry (((e))) ((((E)))-audit_OddEightFollowing_k)=1 ∧ carry (((e))) (audit_OddEightFollowing_k+1)=1)) ∧
  ((audit_OddEightFollowing_k<(((selected))) ∧ audit_OddEightFollowing_Q audit_OddEightFollowing_k=9) ∨
    (audit_OddEightFollowing_k=(((selected))) ∧ (audit_OddEightFollowing_Q audit_OddEightFollowing_k=10 ∨ audit_OddEightFollowing_Q audit_OddEightFollowing_k=11 ∨ audit_OddEightFollowing_Q audit_OddEightFollowing_k=14)))) ∧
  audit_OddEightNineProgress_k<((selected)) ∧ audit_OddEightNineProgress_m≤((selected)) ∧ audit_OddEightNineProgress_m<((E)) ∧ audit_OddEightNineProgress_m<((selected)) ∧
  audit_OddEightNineProgress_m+1≤((selected)) ∧ audit_OddEightNineProgress_m+1<((E)) ∧
  ((selected))-audit_OddEightNineProgress_m<((selected))-((i)) ∧
  ((u)) audit_OddEightNineProgress_k=13 ∧ audit_OddEightNineProgress_T audit_OddEightNineProgress_k=6 ∧ audit_OddEightNineProgress_R audit_OddEightNineProgress_k=14 ∧ audit_OddEightNineProgress_Q audit_OddEightNineProgress_k=9 ∧
  carry ((u)) audit_OddEightNineProgress_m=1 ∧ carry audit_OddEightNineProgress_T audit_OddEightNineProgress_m=0 ∧ carry audit_OddEightNineProgress_R audit_OddEightNineProgress_m=1 ∧
  carry ((u)) (((L))-audit_OddEightNineProgress_m)=0 ∧ carry audit_OddEightNineProgress_T (((L))-audit_OddEightNineProgress_m)=1 ∧ carry audit_OddEightNineProgress_R (((L))-audit_OddEightNineProgress_m)=0 ∧
  ((e)) audit_OddEightNineProgress_k=8+9*carry ((e)) (((E))-audit_OddEightNineProgress_k) ∧ carry ((e)) audit_OddEightNineProgress_m=carry ((e)) (((E))-audit_OddEightNineProgress_k) ∧
  ((let audit_OddOneZeroOnePoint_T := nextColumns ((((u)))) ((((L))))
  let audit_OddOneZeroOnePoint_R := nextColumns audit_OddOneZeroOnePoint_T ((((L))))
  let audit_OddOneZeroOnePoint_Q := nextColumns audit_OddOneZeroOnePoint_R ((((L))))
  ((((u)))) ((audit_OddEightNineProgress_m))=9 ∧ audit_OddOneZeroOnePoint_T ((audit_OddEightNineProgress_m))=9 ∧ audit_OddOneZeroOnePoint_R ((audit_OddEightNineProgress_m))=9 ∧ audit_OddOneZeroOnePoint_Q ((audit_OddEightNineProgress_m))=9 ∧
  carry ((((u)))) (((((L))))-(((audit_OddEightNineProgress_m))+1))=0 ∧ carry audit_OddOneZeroOnePoint_T (((((L))))-(((audit_OddEightNineProgress_m))+1))=1 ∧ carry audit_OddOneZeroOnePoint_R (((((L))))-(((audit_OddEightNineProgress_m))+1))=0 ∧
  carry ((((u)))) (((audit_OddEightNineProgress_m))+1)=1 ∧ carry audit_OddOneZeroOnePoint_T (((audit_OddEightNineProgress_m))+1)=0 ∧ carry audit_OddOneZeroOnePoint_R (((audit_OddEightNineProgress_m))+1)=1) ∧
  carry (((e))) ((((E)))-((audit_OddEightNineProgress_m)-1))≤1 ∧ carry (((e))) ((((E)))-(audit_OddEightNineProgress_m))≤1 ∧
  carry (((e))) ((((E)))-((audit_OddEightNineProgress_m)+1))≤1 ∧ carry (((e))) ((audit_OddEightNineProgress_m)+1)≤1 ∧
  (((u))) (audit_OddEightNineProgress_m)+carry (((e))) ((((E)))-((audit_OddEightNineProgress_m)-1))=output (((e))) (audit_OddEightNineProgress_m)+8+carry (((e))) ((((E)))-(audit_OddEightNineProgress_m)) ∧
  (((e))) (audit_OddEightNineProgress_m)+carry (((e))) ((((E)))-(audit_OddEightNineProgress_m))=1+10*carry (((e))) ((audit_OddEightNineProgress_m)+1) ∧
  (((e))) (audit_OddEightNineProgress_m)=1+9*carry (((e))) ((((E)))-(audit_OddEightNineProgress_m)) ∧ carry (((e))) ((audit_OddEightNineProgress_m)+1)=carry (((e))) ((((E)))-(audit_OddEightNineProgress_m)) ∧
  (((((e))) (audit_OddEightNineProgress_m)=1 ∧ carry (((e))) ((((E)))-(audit_OddEightNineProgress_m))=0 ∧ carry (((e))) ((audit_OddEightNineProgress_m)+1)=0) ∨
    ((((e))) (audit_OddEightNineProgress_m)=10 ∧ carry (((e))) ((((E)))-(audit_OddEightNineProgress_m))=1 ∧ carry (((e))) ((audit_OddEightNineProgress_m)+1)=1))) ∧ ((((e))) (audit_OddEightNineProgress_m)=1+9*carry (((e))) ((((E)))-(audit_OddEightNineProgress_m)) ∧ carry (((e))) ((audit_OddEightNineProgress_m)+1)=carry (((e))) ((((E)))-(audit_OddEightNineProgress_m)) ∧
  carry (((u))) ((audit_OddEightNineProgress_m)+1)=1 ∧ carry (((u))) ((((L)))-((audit_OddEightNineProgress_m)+1))=0 ∧
  carry (nextColumns (((u))) (((L)))) ((audit_OddEightNineProgress_m)+1)=0 ∧
  carry (nextColumns (((u))) (((L)))) ((((L)))-((audit_OddEightNineProgress_m)+1))=1 ∧
  carry (nextColumns (nextColumns (((u))) (((L)))) (((L)))) ((audit_OddEightNineProgress_m)+1)=1 ∧
  carry (nextColumns (nextColumns (((u))) (((L)))) (((L)))) ((((L)))-((audit_OddEightNineProgress_m)+1))=0)) ∧
  ∃ audit_OddOneTenCorridor_count, (let audit_OddOneTenStop_stop := ((audit_OddOneTenCorridor_m)+2*(audit_OddOneTenCorridor_count))+1
  let audit_OddOneTenStop_T := nextColumns ((u)) ((L))
  let audit_OddOneTenStop_R := nextColumns audit_OddOneTenStop_T ((L))
  let audit_OddOneTenStop_Q := nextColumns audit_OddOneTenStop_R ((L))
  ((((e))) (((audit_OddOneTenCorridor_m)+2*(audit_OddOneTenCorridor_count)))=1+9*carry (((e))) ((((E)))-(((audit_OddOneTenCorridor_m)+2*(audit_OddOneTenCorridor_count)))) ∧ carry (((e))) ((((audit_OddOneTenCorridor_m)+2*(audit_OddOneTenCorridor_count)))+1)=carry (((e))) ((((E)))-(((audit_OddOneTenCorridor_m)+2*(audit_OddOneTenCorridor_count)))) ∧
  carry (((u))) ((((audit_OddOneTenCorridor_m)+2*(audit_OddOneTenCorridor_count)))+1)=1 ∧ carry (((u))) ((((L)))-((((audit_OddOneTenCorridor_m)+2*(audit_OddOneTenCorridor_count)))+1))=0 ∧
  carry (nextColumns (((u))) (((L)))) ((((audit_OddOneTenCorridor_m)+2*(audit_OddOneTenCorridor_count)))+1)=0 ∧
  carry (nextColumns (((u))) (((L)))) ((((L)))-((((audit_OddOneTenCorridor_m)+2*(audit_OddOneTenCorridor_count)))+1))=1 ∧
  carry (nextColumns (nextColumns (((u))) (((L)))) (((L)))) ((((audit_OddOneTenCorridor_m)+2*(audit_OddOneTenCorridor_count)))+1)=1 ∧
  carry (nextColumns (nextColumns (((u))) (((L)))) (((L)))) ((((L)))-((((audit_OddOneTenCorridor_m)+2*(audit_OddOneTenCorridor_count)))+1))=0) ∧
  audit_OddOneTenStop_stop≤((selected)) ∧ audit_OddOneTenStop_stop<((E)) ∧ ((u)) audit_OddOneTenStop_stop≠9 ∧
  ((let audit_OddOneTenPoint_T := nextColumns ((((u)))) ((((L))))
  let audit_OddOneTenPoint_R := nextColumns audit_OddOneTenPoint_T ((((L))))
  let audit_OddOneTenPoint_Q := nextColumns audit_OddOneTenPoint_R ((((L))))
  ((((((((u)))) ((audit_OddOneTenStop_stop))))=4 ∧ ((audit_OddOneTenPoint_T ((audit_OddOneTenStop_stop))))=9 ∧ ((audit_OddOneTenPoint_R ((audit_OddOneTenStop_stop))))=9 ∧ ((audit_OddOneTenPoint_Q ((audit_OddOneTenStop_stop))))=9 ∧ ((carry ((((u)))) (((((L))))-(((audit_OddOneTenStop_stop))+1))))=0 ∧ ((carry audit_OddOneTenPoint_T (((((L))))-(((audit_OddOneTenStop_stop))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R (((((L))))-(((audit_OddOneTenStop_stop))+1))))=0) ∨
  (((((((u)))) ((audit_OddOneTenStop_stop))))=5 ∧ ((audit_OddOneTenPoint_T ((audit_OddOneTenStop_stop))))=12 ∧ ((audit_OddOneTenPoint_R ((audit_OddOneTenStop_stop))))=4 ∧ ((audit_OddOneTenPoint_Q ((audit_OddOneTenStop_stop))))=9 ∧ ((carry ((((u)))) (((((L))))-(((audit_OddOneTenStop_stop))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T (((((L))))-(((audit_OddOneTenStop_stop))+1))))=0 ∧ ((carry audit_OddOneTenPoint_R (((((L))))-(((audit_OddOneTenStop_stop))+1))))=0) ∨
  (((((((u)))) ((audit_OddOneTenStop_stop))))=6 ∧ ((audit_OddOneTenPoint_T ((audit_OddOneTenStop_stop))))=14 ∧ ((audit_OddOneTenPoint_R ((audit_OddOneTenStop_stop))))=9 ∧ ((audit_OddOneTenPoint_Q ((audit_OddOneTenStop_stop))))=9 ∧ ((carry ((((u)))) (((((L))))-(((audit_OddOneTenStop_stop))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T (((((L))))-(((audit_OddOneTenStop_stop))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R (((((L))))-(((audit_OddOneTenStop_stop))+1))))=0) ∨
  (((((((u)))) ((audit_OddOneTenStop_stop))))=5 ∧ ((audit_OddOneTenPoint_T ((audit_OddOneTenStop_stop))))=12 ∧ ((audit_OddOneTenPoint_R ((audit_OddOneTenStop_stop))))=4 ∧ ((audit_OddOneTenPoint_Q ((audit_OddOneTenStop_stop))))=10 ∧ ((carry ((((u)))) (((((L))))-(((audit_OddOneTenStop_stop))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T (((((L))))-(((audit_OddOneTenStop_stop))+1))))=0 ∧ ((carry audit_OddOneTenPoint_R (((((L))))-(((audit_OddOneTenStop_stop))+1))))=1) ∨
  (((((((u)))) ((audit_OddOneTenStop_stop))))=5 ∧ ((audit_OddOneTenPoint_T ((audit_OddOneTenStop_stop))))=12 ∧ ((audit_OddOneTenPoint_R ((audit_OddOneTenStop_stop))))=5 ∧ ((audit_OddOneTenPoint_Q ((audit_OddOneTenStop_stop))))=11 ∧ ((carry ((((u)))) (((((L))))-(((audit_OddOneTenStop_stop))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T (((((L))))-(((audit_OddOneTenStop_stop))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R (((((L))))-(((audit_OddOneTenStop_stop))+1))))=0) ∨
  (((((((u)))) ((audit_OddOneTenStop_stop))))=6 ∧ ((audit_OddOneTenPoint_T ((audit_OddOneTenStop_stop))))=13 ∧ ((audit_OddOneTenPoint_R ((audit_OddOneTenStop_stop))))=6 ∧ ((audit_OddOneTenPoint_Q ((audit_OddOneTenStop_stop))))=14 ∧ ((carry ((((u)))) (((((L))))-(((audit_OddOneTenStop_stop))+1))))=0 ∧ ((carry audit_OddOneTenPoint_T (((((L))))-(((audit_OddOneTenStop_stop))+1))))=0 ∧ ((carry audit_OddOneTenPoint_R (((((L))))-(((audit_OddOneTenStop_stop))+1))))=1) ∨
  (((((((u)))) ((audit_OddOneTenStop_stop))))=9 ∧ ((audit_OddOneTenPoint_T ((audit_OddOneTenStop_stop))))=9 ∧ ((audit_OddOneTenPoint_R ((audit_OddOneTenStop_stop))))=9 ∧ ((audit_OddOneTenPoint_Q ((audit_OddOneTenStop_stop))))=9 ∧ ((carry ((((u)))) (((((L))))-(((audit_OddOneTenStop_stop))+1))))=0 ∧ ((carry audit_OddOneTenPoint_T (((((L))))-(((audit_OddOneTenStop_stop))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R (((((L))))-(((audit_OddOneTenStop_stop))+1))))=0)) ∧
  carry ((((u)))) (((audit_OddOneTenStop_stop))+1)=(((((u)))) ((audit_OddOneTenStop_stop))+1)/10 ∧ carry audit_OddOneTenPoint_T (((audit_OddOneTenStop_stop))+1)=audit_OddOneTenPoint_T ((audit_OddOneTenStop_stop))/10 ∧
  carry audit_OddOneTenPoint_R (((audit_OddOneTenStop_stop))+1)=(audit_OddOneTenPoint_R ((audit_OddOneTenStop_stop))+1)/10) ∧ 4≤(((u))) (audit_OddOneTenStop_stop) ∧ (((u))) (audit_OddOneTenStop_stop)≤9 ∧
  carry (((e))) ((((E)))-((audit_OddOneTenStop_stop)-1))≤1 ∧ carry (((e))) ((((E)))-(audit_OddOneTenStop_stop))≤1 ∧
  carry (((e))) ((((E)))-((audit_OddOneTenStop_stop)+1))≤1 ∧ carry (((e))) ((audit_OddOneTenStop_stop)+1)≤1 ∧
  (((u))) (audit_OddOneTenStop_stop)+carry (((e))) ((((E)))-((audit_OddOneTenStop_stop)-1))=output (((e))) (audit_OddOneTenStop_stop)+1+carry (((e))) ((((E)))-(audit_OddOneTenStop_stop)) ∧
  (((e))) (audit_OddOneTenStop_stop)+carry (((e))) ((((E)))-(audit_OddOneTenStop_stop))=((((u))) (audit_OddOneTenStop_stop)-1)+10*carry (((e))) ((audit_OddOneTenStop_stop)+1) ∧
  (((e))) (audit_OddOneTenStop_stop)=((((u))) (audit_OddOneTenStop_stop)-1)+9*carry (((e))) ((((E)))-(audit_OddOneTenStop_stop)) ∧ carry (((e))) ((audit_OddOneTenStop_stop)+1)=carry (((e))) ((((E)))-(audit_OddOneTenStop_stop)) ∧
  ((((u))) (audit_OddOneTenStop_stop)=4 → (((((((e))) (audit_OddOneTenStop_stop)))=(3) ∧ ((carry (((e))) ((((E)))-(audit_OddOneTenStop_stop))))=0 ∧ ((carry (((e))) ((audit_OddOneTenStop_stop)+1)))=0) ∨
  ((((((e))) (audit_OddOneTenStop_stop)))=(3)+9 ∧ ((carry (((e))) ((((E)))-(audit_OddOneTenStop_stop))))=1 ∧ ((carry (((e))) ((audit_OddOneTenStop_stop)+1)))=1))) ∧
  ((((u))) (audit_OddOneTenStop_stop)=5 → (((((((e))) (audit_OddOneTenStop_stop)))=(4) ∧ ((carry (((e))) ((((E)))-(audit_OddOneTenStop_stop))))=0 ∧ ((carry (((e))) ((audit_OddOneTenStop_stop)+1)))=0) ∨
  ((((((e))) (audit_OddOneTenStop_stop)))=(4)+9 ∧ ((carry (((e))) ((((E)))-(audit_OddOneTenStop_stop))))=1 ∧ ((carry (((e))) ((audit_OddOneTenStop_stop)+1)))=1))) ∧
  ((((u))) (audit_OddOneTenStop_stop)=6 → (((((((e))) (audit_OddOneTenStop_stop)))=(5) ∧ ((carry (((e))) ((((E)))-(audit_OddOneTenStop_stop))))=0 ∧ ((carry (((e))) ((audit_OddOneTenStop_stop)+1)))=0) ∨
  ((((((e))) (audit_OddOneTenStop_stop)))=(5)+9 ∧ ((carry (((e))) ((((E)))-(audit_OddOneTenStop_stop))))=1 ∧ ((carry (((e))) ((audit_OddOneTenStop_stop)+1)))=1))) ∧
  ((((u))) (audit_OddOneTenStop_stop)=9 → (((((((e))) (audit_OddOneTenStop_stop)))=(8) ∧ ((carry (((e))) ((((E)))-(audit_OddOneTenStop_stop))))=0 ∧ ((carry (((e))) ((audit_OddOneTenStop_stop)+1)))=0) ∨
  ((((((e))) (audit_OddOneTenStop_stop)))=(8)+9 ∧ ((carry (((e))) ((((E)))-(audit_OddOneTenStop_stop))))=1 ∧ ((carry (((e))) ((audit_OddOneTenStop_stop)+1)))=1)))) ∧
  (∀ audit_OddOneTenStop_s, audit_OddOneTenStop_s<(audit_OddOneTenCorridor_count) → ((((((e)))) ((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s)))=1+9*carry ((((e)))) (((((E))))-((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s)))) ∧ carry ((((e)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s)))+1)=carry ((((e)))) (((((E))))-((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s)))) ∧
  carry ((((u)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s)))+1)=1 ∧ carry ((((u)))) (((((L))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s)))+1))=0 ∧
  carry (nextColumns ((((u)))) ((((L))))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s)))+1)=0 ∧
  carry (nextColumns ((((u)))) ((((L))))) (((((L))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s)))+1))=1 ∧
  carry (nextColumns (nextColumns ((((u)))) ((((L))))) ((((L))))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s)))+1)=1 ∧
  carry (nextColumns (nextColumns ((((u)))) ((((L))))) ((((L))))) (((((L))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s)))+1))=0) ∧ (((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2<(((selected))) ∧
  ((let audit_OddOneTenPoint_T := nextColumns (((((u))))) (((((L)))))
  let audit_OddOneTenPoint_R := nextColumns audit_OddOneTenPoint_T (((((L)))))
  let audit_OddOneTenPoint_Q := nextColumns audit_OddOneTenPoint_R (((((L)))))
  (((((((((u))))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=4 ∧ ((audit_OddOneTenPoint_T ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((audit_OddOneTenPoint_R ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((audit_OddOneTenPoint_Q ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((carry (((((u))))) ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=0 ∧ ((carry audit_OddOneTenPoint_T ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=0) ∨
  ((((((((u))))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=5 ∧ ((audit_OddOneTenPoint_T ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=12 ∧ ((audit_OddOneTenPoint_R ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=4 ∧ ((audit_OddOneTenPoint_Q ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((carry (((((u))))) ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=0 ∧ ((carry audit_OddOneTenPoint_R ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=0) ∨
  ((((((((u))))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=6 ∧ ((audit_OddOneTenPoint_T ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=14 ∧ ((audit_OddOneTenPoint_R ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((audit_OddOneTenPoint_Q ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((carry (((((u))))) ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=0) ∨
  ((((((((u))))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=5 ∧ ((audit_OddOneTenPoint_T ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=12 ∧ ((audit_OddOneTenPoint_R ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=4 ∧ ((audit_OddOneTenPoint_Q ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=10 ∧ ((carry (((((u))))) ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=0 ∧ ((carry audit_OddOneTenPoint_R ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=1) ∨
  ((((((((u))))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=5 ∧ ((audit_OddOneTenPoint_T ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=12 ∧ ((audit_OddOneTenPoint_R ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=5 ∧ ((audit_OddOneTenPoint_Q ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=11 ∧ ((carry (((((u))))) ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=1 ∧ ((carry audit_OddOneTenPoint_T ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=0) ∨
  ((((((((u))))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=6 ∧ ((audit_OddOneTenPoint_T ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=13 ∧ ((audit_OddOneTenPoint_R ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=6 ∧ ((audit_OddOneTenPoint_Q ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=14 ∧ ((carry (((((u))))) ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=0 ∧ ((carry audit_OddOneTenPoint_T ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=0 ∧ ((carry audit_OddOneTenPoint_R ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=1) ∨
  ((((((((u))))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((audit_OddOneTenPoint_T ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((audit_OddOneTenPoint_R ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((audit_OddOneTenPoint_Q ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=9 ∧ ((carry (((((u))))) ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=0 ∧ ((carry audit_OddOneTenPoint_T ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=1 ∧ ((carry audit_OddOneTenPoint_R ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1))))=0)) ∧
  carry (((((u))))) (((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1)=((((((u))))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1)/10 ∧ carry audit_OddOneTenPoint_T (((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1)=audit_OddOneTenPoint_T ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))/10 ∧
  carry audit_OddOneTenPoint_R (((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1)=(audit_OddOneTenPoint_R ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))+1)/10) ∧ 4≤((((u)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)) ∧ ((((u)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))≤9 ∧
  carry ((((e)))) (((((E))))-((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))-1))≤1 ∧ carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))≤1 ∧
  carry ((((e)))) (((((E))))-((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))+1))≤1 ∧ carry ((((e)))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))+1)≤1 ∧
  ((((u)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))+carry ((((e)))) (((((E))))-((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))-1))=output ((((e)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))+1+carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))) ∧
  ((((e)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))+carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))=(((((u)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))-1)+10*carry ((((e)))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))+1) ∧
  ((((e)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))=(((((u)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))-1)+9*carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))) ∧ carry ((((e)))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))+1)=carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))) ∧
  (((((u)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))=4 → ((((((((e)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))))=(3) ∧ ((carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=0 ∧ ((carry ((((e)))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))+1)))=0) ∨
  (((((((e)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))))=(3)+9 ∧ ((carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=1 ∧ ((carry ((((e)))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))+1)))=1))) ∧
  (((((u)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))=5 → ((((((((e)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))))=(4) ∧ ((carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=0 ∧ ((carry ((((e)))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))+1)))=0) ∨
  (((((((e)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))))=(4)+9 ∧ ((carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=1 ∧ ((carry ((((e)))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))+1)))=1))) ∧
  (((((u)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))=6 → ((((((((e)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))))=(5) ∧ ((carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=0 ∧ ((carry ((((e)))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))+1)))=0) ∨
  (((((((e)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))))=(5)+9 ∧ ((carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=1 ∧ ((carry ((((e)))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))+1)))=1))) ∧
  (((((u)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))=9 → ((((((((e)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))))=(8) ∧ ((carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=0 ∧ ((carry ((((e)))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))+1)))=0) ∨
  (((((((e)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))))=(8)+9 ∧ ((carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)))))=1 ∧ ((carry ((((e)))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1))+1)))=1)))) ∧ (((u))) ((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+1)=9 ∧
  ((let audit_OddOneZeroOnePoint_T := nextColumns (((((u))))) (((((L)))))
  let audit_OddOneZeroOnePoint_R := nextColumns audit_OddOneZeroOnePoint_T (((((L)))))
  let audit_OddOneZeroOnePoint_Q := nextColumns audit_OddOneZeroOnePoint_R (((((L)))))
  (((((u))))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2)))=9 ∧ audit_OddOneZeroOnePoint_T ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2)))=9 ∧ audit_OddOneZeroOnePoint_R ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2)))=9 ∧ audit_OddOneZeroOnePoint_Q ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2)))=9 ∧
  carry (((((u))))) ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2)))+1))=0 ∧ carry audit_OddOneZeroOnePoint_T ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2)))+1))=1 ∧ carry audit_OddOneZeroOnePoint_R ((((((L)))))-(((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2)))+1))=0 ∧
  carry (((((u))))) (((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2)))+1)=1 ∧ carry audit_OddOneZeroOnePoint_T (((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2)))+1)=0 ∧ carry audit_OddOneZeroOnePoint_R (((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2)))+1)=1) ∧
  carry ((((e)))) (((((E))))-((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))-1))≤1 ∧ carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2)))≤1 ∧
  carry ((((e)))) (((((E))))-((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))+1))≤1 ∧ carry ((((e)))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))+1)≤1 ∧
  ((((u)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))+carry ((((e)))) (((((E))))-((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))-1))=output ((((e)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))+8+carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))) ∧
  ((((e)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))+carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2)))=1+10*carry ((((e)))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))+1) ∧
  ((((e)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))=1+9*carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))) ∧ carry ((((e)))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))+1)=carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))) ∧
  ((((((e)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))=1 ∧ carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2)))=0 ∧ carry ((((e)))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))+1)=0) ∨
    (((((e)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))=10 ∧ carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2)))=1 ∧ carry ((((e)))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))+1)=1))) ∧ (((((e)))) (((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))=1+9*carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))) ∧ carry ((((e)))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))+1)=carry ((((e)))) (((((E))))-(((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))) ∧
  carry ((((u)))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))+1)=1 ∧ carry ((((u)))) (((((L))))-((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))+1))=0 ∧
  carry (nextColumns ((((u)))) ((((L))))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))+1)=0 ∧
  carry (nextColumns ((((u)))) ((((L))))) (((((L))))-((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))+1))=1 ∧
  carry (nextColumns (nextColumns ((((u)))) ((((L))))) ((((L))))) ((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))+1)=1 ∧
  carry (nextColumns (nextColumns ((((u)))) ((((L))))) ((((L))))) (((((L))))-((((((audit_OddOneTenCorridor_m)+2*audit_OddOneTenStop_s))+2))+1))=0))) ∧
  (∀ audit_OddOneTenStop_j, (audit_OddOneTenCorridor_m)<audit_OddOneTenStop_j → audit_OddOneTenStop_j<audit_OddOneTenStop_stop → (let audit_OddOneZeroOnePoint_T := nextColumns (((u))) (((L)))
  let audit_OddOneZeroOnePoint_R := nextColumns audit_OddOneZeroOnePoint_T (((L)))
  let audit_OddOneZeroOnePoint_Q := nextColumns audit_OddOneZeroOnePoint_R (((L)))
  (((u))) (audit_OddOneTenStop_j)=9 ∧ audit_OddOneZeroOnePoint_T (audit_OddOneTenStop_j)=9 ∧ audit_OddOneZeroOnePoint_R (audit_OddOneTenStop_j)=9 ∧ audit_OddOneZeroOnePoint_Q (audit_OddOneTenStop_j)=9 ∧
  carry (((u))) ((((L)))-((audit_OddOneTenStop_j)+1))=0 ∧ carry audit_OddOneZeroOnePoint_T ((((L)))-((audit_OddOneTenStop_j)+1))=1 ∧ carry audit_OddOneZeroOnePoint_R ((((L)))-((audit_OddOneTenStop_j)+1))=0 ∧
  carry (((u))) ((audit_OddOneTenStop_j)+1)=1 ∧ carry audit_OddOneZeroOnePoint_T ((audit_OddOneTenStop_j)+1)=0 ∧ carry audit_OddOneZeroOnePoint_R ((audit_OddOneTenStop_j)+1)=1)) ∧
  ((audit_OddOneTenStop_stop<((selected)) ∧ audit_OddOneTenStop_Q audit_OddOneTenStop_stop=9 ∧
      ((((((u)) audit_OddOneTenStop_stop))=4 ∧ ((audit_OddOneTenStop_T audit_OddOneTenStop_stop))=9 ∧ ((audit_OddOneTenStop_R audit_OddOneTenStop_stop))=9 ∧ ((carry ((u)) (((L))-(audit_OddOneTenStop_stop+1))))=0 ∧ ((carry audit_OddOneTenStop_T (((L))-(audit_OddOneTenStop_stop+1))))=1 ∧ ((carry audit_OddOneTenStop_R (((L))-(audit_OddOneTenStop_stop+1))))=0) ∨
  (((((u)) audit_OddOneTenStop_stop))=5 ∧ ((audit_OddOneTenStop_T audit_OddOneTenStop_stop))=12 ∧ ((audit_OddOneTenStop_R audit_OddOneTenStop_stop))=4 ∧ ((carry ((u)) (((L))-(audit_OddOneTenStop_stop+1))))=1 ∧ ((carry audit_OddOneTenStop_T (((L))-(audit_OddOneTenStop_stop+1))))=0 ∧ ((carry audit_OddOneTenStop_R (((L))-(audit_OddOneTenStop_stop+1))))=0) ∨
  (((((u)) audit_OddOneTenStop_stop))=6 ∧ ((audit_OddOneTenStop_T audit_OddOneTenStop_stop))=14 ∧ ((audit_OddOneTenStop_R audit_OddOneTenStop_stop))=9 ∧ ((carry ((u)) (((L))-(audit_OddOneTenStop_stop+1))))=1 ∧ ((carry audit_OddOneTenStop_T (((L))-(audit_OddOneTenStop_stop+1))))=1 ∧ ((carry audit_OddOneTenStop_R (((L))-(audit_OddOneTenStop_stop+1))))=0))) ∨
   (audit_OddOneTenStop_stop=((selected)) ∧
      ((((((u)) audit_OddOneTenStop_stop))=5 ∧ ((audit_OddOneTenStop_T audit_OddOneTenStop_stop))=12 ∧ ((audit_OddOneTenStop_R audit_OddOneTenStop_stop))=4 ∧ ((audit_OddOneTenStop_Q audit_OddOneTenStop_stop))=10 ∧ ((carry ((u)) (((L))-(audit_OddOneTenStop_stop+1))))=1 ∧ ((carry audit_OddOneTenStop_T (((L))-(audit_OddOneTenStop_stop+1))))=0 ∧ ((carry audit_OddOneTenStop_R (((L))-(audit_OddOneTenStop_stop+1))))=1) ∨
  (((((u)) audit_OddOneTenStop_stop))=5 ∧ ((audit_OddOneTenStop_T audit_OddOneTenStop_stop))=12 ∧ ((audit_OddOneTenStop_R audit_OddOneTenStop_stop))=5 ∧ ((audit_OddOneTenStop_Q audit_OddOneTenStop_stop))=11 ∧ ((carry ((u)) (((L))-(audit_OddOneTenStop_stop+1))))=1 ∧ ((carry audit_OddOneTenStop_T (((L))-(audit_OddOneTenStop_stop+1))))=1 ∧ ((carry audit_OddOneTenStop_R (((L))-(audit_OddOneTenStop_stop+1))))=0) ∨
  (((((u)) audit_OddOneTenStop_stop))=6 ∧ ((audit_OddOneTenStop_T audit_OddOneTenStop_stop))=13 ∧ ((audit_OddOneTenStop_R audit_OddOneTenStop_stop))=6 ∧ ((audit_OddOneTenStop_Q audit_OddOneTenStop_stop))=14 ∧ ((carry ((u)) (((L))-(audit_OddOneTenStop_stop+1))))=0 ∧ ((carry audit_OddOneTenStop_T (((L))-(audit_OddOneTenStop_stop+1))))=0 ∧ ((carry audit_OddOneTenStop_R (((L))-(audit_OddOneTenStop_stop+1))))=1))))) ∧
    (selected)-((audit_OddOneTenCorridor_m+2*audit_OddOneTenCorridor_count)+1)<(selected)-(i))) := by
  simpa only [FourFollowing,FourNextRows,FourNextStrictRows,FourNextExitRows,OddFourFourNineProgress,OddSevenFollowing,OddSevenPoint,OddSevenNextRows,OddEightFollowing,OddEightPoint,OddEightNextRows,OddEightNineProgress,OddEightIncoming,OddOneZeroOnePoint,OddOneTenFrame,OddOneTenCorridor,OddOneTenStop,OddOneTenIncoming,OddOneTenPoint,OddOneTenRows,OddMatchedCases,OddOneTenPairRecord,OddOneTenStrictDepartures,OddOneTenSelectedDepartures] using (P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor.selected_odd_eight_one_ten_corridor e u E L i selected he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hELow hFour hBefore hSelectedRoom hPrefix hExit)

#print axioms P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor.actual_low_one_zero_one_back_zero_one_zero_covered
#print axioms P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor.physical_one_ten_same_mask_incoming
#print axioms P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor.same_mask_paired_first_non_nine
#print axioms P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor.selected_odd_eight_one_ten_corridor
