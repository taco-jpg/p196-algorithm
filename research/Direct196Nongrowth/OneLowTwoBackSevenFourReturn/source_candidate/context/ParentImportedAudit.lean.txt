import P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackEightDeparture
open P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance
open P196.Direct196Nongrowth.OneLowTwoBackThreeFourNine
open P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance
set_option autoImplicit false

example
    (u : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    ((((u i))=5 ∧ ((T i))=11 ∧ ((R i))=4 ∧ ((Q i))=9 ∧ ((carry u (L-(i+1))))=1 ∧ ((carry T (L-(i+1))))=1 ∧ ((carry R (L-(i+1))))=0) ∨
  (((u i))=7 ∧ ((T i))=14 ∧ ((R i))=9 ∧ ((Q i))=9 ∧ ((carry u (L-(i+1))))=0 ∧ ((carry T (L-(i+1))))=0 ∧ ((carry R (L-(i+1))))=0) ∨
  (((u i))=5 ∧ ((T i))=11 ∧ ((R i))=4 ∧ ((Q i))=10 ∧ ((carry u (L-(i+1))))=1 ∧ ((carry T (L-(i+1))))=1 ∧ ((carry R (L-(i+1))))=1) ∨
  (((u i))=6 ∧ ((T i))=12 ∧ ((R i))=5 ∧ ((Q i))=11 ∧ ((carry u (L-(i+1))))=0 ∧ ((carry T (L-(i+1))))=0 ∧ ((carry R (L-(i+1))))=0) ∨
  (((u i))=6 ∧ ((T i))=12 ∧ ((R i))=6 ∧ ((Q i))=14 ∧ ((carry u (L-(i+1))))=0 ∧ ((carry T (L-(i+1))))=1 ∧ ((carry R (L-(i+1))))=1)) ∧
    carry u (i+1)=u i/10 ∧
    carry T (i+1)=(T i+1)/10 ∧ carry R (i+1)=(R i+1)/10 := by
  simpa only [SevenNextRows] using (P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance.actual_low_zero_one_one_back_zero_one_zero u L i hu hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover)

example
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hULow : carry u i = 0) (hUBack : carry u (L-i) = 1)
    (hTLow : carry (nextColumns u L) i = 1)
    (hTBack : carry (nextColumns u L) (L-i) = 1)
    (hRLow : carry (nextColumns (nextColumns u L) L) i = 0)
    (hUpper : u i ≤ 11) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u i=9 ∧ T i=9 ∧ R i=0 ∧ Q i≤1 := by
  simpa only [] using (P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance.actual_low_zero_one_zero_back_one_one_small u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hUpper)

example
    (e u : Nat → Nat) (E L j : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ k, k<L → nextColumns e E k=u k)
    (hj : j<E) (hFirst : u 0=1)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u j=0) (hUB : carry u (L-j)=0)
    (hTL : carry (nextColumns u L) j=0)
    (hTB : carry (nextColumns u L) (L-j)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) j=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-j)=0)
    (hECurrent : e j=4+9*carry e (E-j))
    (hEMatched : carry e (j+1)=carry e (E-j))
    (hSeven : u j=7)
    (hNine : nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hNextCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q (j+1)=9 ∨ Q (j+1)=10 ∨ Q (j+1)=11 ∨ Q (j+1)=14) :
    (let k := (j)+1
  let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  (u) (j)=7 ∧ T (j)=14 ∧ R (j)=9 ∧ Q (j)=9 ∧ k<(E) ∧
  (e) (j)=4+9*carry (e) ((E)-(j)) ∧ carry (e) k=carry (e) ((E)-(j)) ∧
  carry (u) k=0 ∧ carry T k=1 ∧ carry R k=1 ∧
  carry (u) ((L)-k)=0 ∧ carry T ((L)-k)=1 ∧ carry R ((L)-k)=0 ∧
  (((((u) k))=5 ∧ ((T k))=11 ∧ ((R k))=4 ∧ ((Q k))=9 ∧ ((carry (u) ((L)-(k+1))))=1 ∧ ((carry T ((L)-(k+1))))=1 ∧ ((carry R ((L)-(k+1))))=0) ∨
  ((((u) k))=7 ∧ ((T k))=14 ∧ ((R k))=9 ∧ ((Q k))=9 ∧ ((carry (u) ((L)-(k+1))))=0 ∧ ((carry T ((L)-(k+1))))=0 ∧ ((carry R ((L)-(k+1))))=0) ∨
  ((((u) k))=5 ∧ ((T k))=11 ∧ ((R k))=4 ∧ ((Q k))=10 ∧ ((carry (u) ((L)-(k+1))))=1 ∧ ((carry T ((L)-(k+1))))=1 ∧ ((carry R ((L)-(k+1))))=1) ∨
  ((((u) k))=6 ∧ ((T k))=12 ∧ ((R k))=5 ∧ ((Q k))=11 ∧ ((carry (u) ((L)-(k+1))))=0 ∧ ((carry T ((L)-(k+1))))=0 ∧ ((carry R ((L)-(k+1))))=0) ∨
  ((((u) k))=6 ∧ ((T k))=12 ∧ ((R k))=6 ∧ ((Q k))=14 ∧ ((carry (u) ((L)-(k+1))))=0 ∧ ((carry T ((L)-(k+1))))=1 ∧ ((carry R ((L)-(k+1))))=1)) ∧
  (e) k=((u) k-4)+9*carry (e) ((E)-k) ∧ carry (e) (k+1)=carry (e) ((E)-k) ∧
  carry (u) (k+1)=(u) k/10 ∧ carry T (k+1)=(T k+1)/10 ∧
  carry R (k+1)=(R k+1)/10) := by
  simpa only [SevenAdvanceProfile,SevenNextRows] using (P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance.physical_seven_advance e u E L j he hu hEL heg heu hj hFirst hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hECurrent hEMatched hSeven hNine hNextCover)

example


    (e u : Nat → Nat) (E L start i selected : Nat)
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
    (hPrevious : e (i-1)=8+9*carry e (E-(i-1)))
    (hMatched : carry e i=carry e (E-(i-1)))
    (hEight : u i=8)
    (hFirst : u 0=1)
    (hStart : start≤i) (hBetween : i≤selected) (hSelectedL : selected<L)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14)
    (hPrefix : ∀ j, start≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    ((((let k := ((((i))))+1
  let T := nextColumns ((((u)))) ((((L))))
  let R := nextColumns T ((((L))))
  let Q := nextColumns R ((((L))))
  (((((((e))))) (((((i)))))=0 ∧ carry (((((e))))) ((((((E)))))-(((((i))))))=0 ∧ carry (((((e))))) ((((((i)))))+1)=0) ∨
    ((((((e))))) (((((i)))))=9 ∧ carry (((((e))))) ((((((E)))))-(((((i))))))=1 ∧ carry (((((e))))) ((((((E)))))-((((((i)))))+1))=1 ∧ carry (((((e))))) ((((((i)))))+1)=1 ∧
      (((((e))))) ((((((i)))))-1)=17 ∧ carry (((((e))))) ((((((E)))))-((((((i)))))-1))=1 ∧ carry (((((e))))) (((((i)))))=1)) ∧
  ((((((((u)))) ((((i))))))=4 ∧ ((T ((((i))))))=9 ∧ ((R ((((i))))))=9 ∧ ((Q ((((i))))))=9 ∧ ((carry ((((u)))) (((((L))))-(((((i))))+1))))=0 ∧ ((carry T (((((L))))-(((((i))))+1))))=1 ∧ ((carry R (((((L))))-(((((i))))+1))))=1) ∨
  (((((((u)))) ((((i))))))=6 ∧ ((T ((((i))))))=14 ∧ ((R ((((i))))))=9 ∧ ((Q ((((i))))))=9 ∧ ((carry ((((u)))) (((((L))))-(((((i))))+1))))=1 ∧ ((carry T (((((L))))-(((((i))))+1))))=1 ∧ ((carry R (((((L))))-(((((i))))+1))))=1) ∨
  (((((((u)))) ((((i))))))=8 ∧ ((T ((((i))))))=17 ∧ ((R ((((i))))))=14 ∧ ((Q ((((i))))))=9 ∧ ((carry ((((u)))) (((((L))))-(((((i))))+1))))=0 ∧ ((carry T (((((L))))-(((((i))))+1))))=0 ∧ ((carry R (((((L))))-(((((i))))+1))))=1) ∨
  (((((((u)))) ((((i))))))=8 ∧ ((T ((((i))))))=17 ∧ ((R ((((i))))))=15 ∧ ((Q ((((i))))))=10 ∧ ((carry ((((u)))) (((((L))))-(((((i))))+1))))=0 ∧ ((carry T (((((L))))-(((((i))))+1))))=1 ∧ ((carry R (((((L))))-(((((i))))+1))))=0) ∨
  (((((((u)))) ((((i))))))=8 ∧ ((T ((((i))))))=17 ∧ ((R ((((i))))))=15 ∧ ((Q ((((i))))))=11 ∧ ((carry ((((u)))) (((((L))))-(((((i))))+1))))=0 ∧ ((carry T (((((L))))-(((((i))))+1))))=1 ∧ ((carry R (((((L))))-(((((i))))+1))))=1) ∨
  (((((((u)))) ((((i))))))=8 ∧ ((T ((((i))))))=18 ∧ ((R ((((i))))))=17 ∧ ((Q ((((i))))))=14 ∧ ((carry ((((u)))) (((((L))))-(((((i))))+1))))=1 ∧ ((carry T (((((L))))-(((((i))))+1))))=1 ∧ ((carry R (((((L))))-(((((i))))+1))))=0) ∨
  (((((((u)))) ((((i))))))=9 ∧ ((T ((((i))))))=9 ∧ ((R ((((i))))))=9 ∧ ((Q ((((i))))))=9 ∧ ((carry ((((u)))) (((((L))))-(((((i))))+1))))=0 ∧ ((carry T (((((L))))-(((((i))))+1))))=1 ∧ ((carry R (((((L))))-(((((i))))+1))))=1)) ∧
  carry ((((u)))) (((((i))))+1)=(((((u)))) ((((i))))+1)/10 ∧ carry T (((((i))))+1)=T ((((i))))/10 ∧ carry R (((((i))))+1)=R ((((i))))/10 ∧
  (Q ((((selected))))=10 ∨ Q ((((selected))))=11 ∨ Q ((((selected))))=14) ∧
  (∀ j, ((((start))))≤j → j<((((selected)))) → Q j=9) ∧
  ((((((i))))=((((selected)))) ∧ ((((((((u)))) ((((i))))))=8 ∧ ((T ((((i))))))=17 ∧ ((R ((((i))))))=15 ∧ ((Q ((((i))))))=10 ∧ ((carry ((((u)))) (((((L))))-(((((i))))+1))))=0 ∧ ((carry T (((((L))))-(((((i))))+1))))=1 ∧ ((carry R (((((L))))-(((((i))))+1))))=0) ∨
    (((((((u)))) ((((i))))))=8 ∧ ((T ((((i))))))=17 ∧ ((R ((((i))))))=15 ∧ ((Q ((((i))))))=11 ∧ ((carry ((((u)))) (((((L))))-(((((i))))+1))))=0 ∧ ((carry T (((((L))))-(((((i))))+1))))=1 ∧ ((carry R (((((L))))-(((((i))))+1))))=1) ∨
    (((((((u)))) ((((i))))))=8 ∧ ((T ((((i))))))=18 ∧ ((R ((((i))))))=17 ∧ ((Q ((((i))))))=14 ∧ ((carry ((((u)))) (((((L))))-(((((i))))+1))))=1 ∧ ((carry T (((((L))))-(((((i))))+1))))=1 ∧ ((carry R (((((L))))-(((((i))))+1))))=0))) ∨
   (((((i))))<((((selected)))) ∧ k≤((((selected)))) ∧ k<((((E)))) ∧ ((((selected))))-k<((((selected))))-((((i)))) ∧
    (let k := (((((i)))))+1
  let T := nextColumns (((((u))))) (((((L)))))
  let R := nextColumns T (((((L)))))
  let Q := nextColumns R (((((L)))))
  (((((u))))) (((((i)))))=8 ∧ T (((((i)))))=17 ∧ R (((((i)))))=14 ∧ Q (((((i)))))=9 ∧
  carry (((((u))))) ((((((L)))))-k)=0 ∧ carry T ((((((L)))))-k)=0 ∧ carry R ((((((L)))))-k)=1 ∧
  carry (((((u))))) k=0 ∧ carry T k=1 ∧ carry R k=1 ∧
  ((((((((e)))))) ((((((i))))))=0 ∧ carry ((((((e)))))) (((((((E))))))-((((((i)))))))=0 ∧ carry ((((((e)))))) (((((((i))))))+1)=0) ∨
    (((((((e)))))) ((((((i))))))=9 ∧ carry ((((((e)))))) (((((((E))))))-((((((i)))))))=1 ∧ carry ((((((e)))))) (((((((E))))))-(((((((i))))))+1))=1 ∧ carry ((((((e)))))) (((((((i))))))+1)=1 ∧
      ((((((e)))))) (((((((i))))))-1)=17 ∧ carry ((((((e)))))) (((((((E))))))-(((((((i))))))-1))=1 ∧ carry ((((((e)))))) ((((((i))))))=1)) ∧
  (((((((((u))))) k))=3 ∧ ((T k))=6 ∧ ((R k))=14 ∧ ((Q k))=9 ∧ ((carry (((((u))))) ((((((L)))))-(k+1))))=0 ∧ ((carry T ((((((L)))))-(k+1))))=1 ∧ ((carry R ((((((L)))))-(k+1))))=0) ∨
    ((((((((u))))) k))=3 ∧ ((T k))=6 ∧ ((R k))=14 ∧ ((Q k))=10 ∧ ((carry (((((u))))) ((((((L)))))-(k+1))))=0 ∧ ((carry T ((((((L)))))-(k+1))))=1 ∧ ((carry R ((((((L)))))-(k+1))))=1) ∨
    ((((((((u))))) k))=3 ∧ ((T k))=7 ∧ ((R k))=15 ∧ ((Q k))=11 ∧ ((carry (((((u))))) ((((((L)))))-(k+1))))=1 ∧ ((carry T ((((((L)))))-(k+1))))=0 ∧ ((carry R ((((((L)))))-(k+1))))=0) ∨
    ((((((((u))))) k))=3 ∧ ((T k))=7 ∧ ((R k))=16 ∧ ((Q k))=14 ∧ ((carry (((((u))))) ((((((L)))))-(k+1))))=1 ∧ ((carry T ((((((L)))))-(k+1))))=1 ∧ ((carry R ((((((L)))))-(k+1))))=1)) ∧
  (((((u))))) k=3 ∧ carry (((((u))))) (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1 ∧
  (((((e))))) k=3+9*carry (((((e))))) ((((((E)))))-k) ∧ carry (((((e))))) (k+1)=carry (((((e))))) ((((((E)))))-k) ∧
  (((((((e))))) k=3 ∧ carry (((((e))))) ((((((E)))))-k)=0 ∧ carry (((((e))))) (k+1)=0) ∨
   ((((((e))))) k=12 ∧ carry (((((e))))) ((((((E)))))-k)=1 ∧ carry (((((e))))) (k+1)=1)) ∧
  ((((((e))))) (((((i)))))=9 → (((((e))))) k=12 ∧ carry (((((e))))) ((((((E)))))-k)=1 ∧ carry (((((e))))) (k+1)=1)) ∧
    ((k<((((selected)))) ∧ ((((u)))) k=3 ∧ T k=6 ∧ R k=14 ∧ Q k=9 ∧
        carry ((((u)))) (((((L))))-(k+1))=0 ∧ carry T (((((L))))-(k+1))=1 ∧ carry R (((((L))))-(k+1))=0) ∨
     (k=((((selected)))) ∧ ((((((((u)))) k))=3 ∧ ((T k))=6 ∧ ((R k))=14 ∧ ((Q k))=10 ∧ ((carry ((((u)))) (((((L))))-(k+1))))=0 ∧ ((carry T (((((L))))-(k+1))))=1 ∧ ((carry R (((((L))))-(k+1))))=1) ∨
    (((((((u)))) k))=3 ∧ ((T k))=7 ∧ ((R k))=15 ∧ ((Q k))=11 ∧ ((carry ((((u)))) (((((L))))-(k+1))))=1 ∧ ((carry T (((((L))))-(k+1))))=0 ∧ ((carry R (((((L))))-(k+1))))=0) ∨
    (((((((u)))) k))=3 ∧ ((T k))=7 ∧ ((R k))=16 ∧ ((Q k))=14 ∧ ((carry ((((u)))) (((((L))))-(k+1))))=1 ∧ ((carry T (((((L))))-(k+1))))=1 ∧ ((carry R (((((L))))-(k+1))))=1))))))) ∧
  ((((i)))+1<(((selected))) →
    let p := (((i)))+1
    let j := p+1
    let T := nextColumns (((u))) (((L)))
    let R := nextColumns T (((L)))
    let Q := nextColumns R (((L)))
    (let j := (p)+1
  let T := nextColumns ((((u)))) ((((L))))
  let R := nextColumns T ((((L))))
  let Q := nextColumns R ((((L))))
  ((((u)))) (p)=3 ∧ T (p)=6 ∧ R (p)=14 ∧ Q (p)=9 ∧ j<((((E)))) ∧
  ((((e)))) (p)=3+9*carry ((((e)))) (((((E))))-(p)) ∧ carry ((((e)))) j=carry ((((e)))) (((((E))))-(p)) ∧
  carry ((((u)))) j=0 ∧ carry T j=0 ∧ carry R j=1 ∧
  carry ((((u)))) (((((L))))-j)=0 ∧ carry T (((((L))))-j)=1 ∧ carry R (((((L))))-j)=0 ∧
  ((((((((u)))) j))=4 ∧ ((T j))=9 ∧ ((R j))=9 ∧ ((Q j))=9 ∧ ((carry ((((u)))) (((((L))))-(j+1))))=1 ∧ ((carry T (((((L))))-(j+1))))=1 ∧ ((carry R (((((L))))-(j+1))))=0) ∨
  (((((((u)))) j))=6 ∧ ((T j))=12 ∧ ((R j))=4 ∧ ((Q j))=9 ∧ ((carry ((((u)))) (((((L))))-(j+1))))=0 ∧ ((carry T (((((L))))-(j+1))))=0 ∧ ((carry R (((((L))))-(j+1))))=0) ∨
  (((((((u)))) j))=7 ∧ ((T j))=14 ∧ ((R j))=9 ∧ ((Q j))=9 ∧ ((carry ((((u)))) (((((L))))-(j+1))))=0 ∧ ((carry T (((((L))))-(j+1))))=1 ∧ ((carry R (((((L))))-(j+1))))=0) ∨
  (((((((u)))) j))=6 ∧ ((T j))=12 ∧ ((R j))=4 ∧ ((Q j))=10 ∧ ((carry ((((u)))) (((((L))))-(j+1))))=0 ∧ ((carry T (((((L))))-(j+1))))=0 ∧ ((carry R (((((L))))-(j+1))))=1) ∨
  (((((((u)))) j))=6 ∧ ((T j))=12 ∧ ((R j))=5 ∧ ((Q j))=11 ∧ ((carry ((((u)))) (((((L))))-(j+1))))=0 ∧ ((carry T (((((L))))-(j+1))))=1 ∧ ((carry R (((((L))))-(j+1))))=0) ∨
  (((((((u)))) j))=6 ∧ ((T j))=13 ∧ ((R j))=6 ∧ ((Q j))=14 ∧ ((carry ((((u)))) (((((L))))-(j+1))))=1 ∧ ((carry T (((((L))))-(j+1))))=0 ∧ ((carry R (((((L))))-(j+1))))=1)) ∧
  ((((e)))) j=(((((u)))) j-3)+9*carry ((((e)))) (((((E))))-j) ∧ carry ((((e)))) (j+1)=carry ((((e)))) (((((E))))-j) ∧
  carry ((((u)))) (j+1)=((((u)))) j/10 ∧ carry T (j+1)=T j/10 ∧
  carry R (j+1)=(R j+1)/10) ∧ j≤(((selected))) ∧ (((selected)))-j<(((selected)))-p ∧
    ((j<(((selected))) ∧ Q j=9 ∧
        (((((((u))) j))=4 ∧ ((T j))=9 ∧ ((R j))=9 ∧ ((carry (((u))) ((((L)))-(j+1))))=1 ∧ ((carry T ((((L)))-(j+1))))=1 ∧ ((carry R ((((L)))-(j+1))))=0) ∨
  ((((((u))) j))=6 ∧ ((T j))=12 ∧ ((R j))=4 ∧ ((carry (((u))) ((((L)))-(j+1))))=0 ∧ ((carry T ((((L)))-(j+1))))=0 ∧ ((carry R ((((L)))-(j+1))))=0) ∨
  ((((((u))) j))=7 ∧ ((T j))=14 ∧ ((R j))=9 ∧ ((carry (((u))) ((((L)))-(j+1))))=0 ∧ ((carry T ((((L)))-(j+1))))=1 ∧ ((carry R ((((L)))-(j+1))))=0)) ∧
        ((((u))) j=6 → j+1=(((selected))) ∧ (((selected)))=(((E))) ∧
          (((u))) (j+1)=1 ∧ T (j+1)=2 ∧ R (j+1)=5 ∧ Q (j+1)=10) ∧
        ((((u))) 1=7 → (((u))) j≠6)) ∨
     (j=(((selected))) ∧ (((((((u))) j))=6 ∧ ((T j))=12 ∧ ((R j))=4 ∧ ((Q j))=10 ∧ ((carry (((u))) ((((L)))-(j+1))))=0 ∧ ((carry T ((((L)))-(j+1))))=0 ∧ ((carry R ((((L)))-(j+1))))=1) ∨
  ((((((u))) j))=6 ∧ ((T j))=12 ∧ ((R j))=5 ∧ ((Q j))=11 ∧ ((carry (((u))) ((((L)))-(j+1))))=0 ∧ ((carry T ((((L)))-(j+1))))=1 ∧ ((carry R ((((L)))-(j+1))))=0) ∨
  ((((((u))) j))=6 ∧ ((T j))=13 ∧ ((R j))=6 ∧ ((Q j))=14 ∧ ((carry (((u))) ((((L)))-(j+1))))=1 ∧ ((carry T ((((L)))-(j+1))))=0 ∧ ((carry R ((((L)))-(j+1))))=1)))))) ∧
  (((i))+2<((selected)) → ((u)) (((i))+2)=4 →
    let j := ((i))+2
    let k := j+1
    (let k := (j)+1
  let T := nextColumns (((u))) (((L)))
  let R := nextColumns T (((L)))
  let Q := nextColumns R (((L)))
  k<(((E))) ∧ (((u))) k≤11 ∧ (((u))) k=9 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧
  carry (((u))) ((((L)))-(k+1))=1 ∧ carry T ((((L)))-(k+1))=1 ∧ carry R ((((L)))-(k+1))=0 ∧
  carry (((u))) (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=1 ∧
  (((e))) (j)=1+9*carry (((e))) ((((E)))-(j)) ∧ carry (((e))) k=carry (((e))) ((((E)))-(j)) ∧
  (((e))) k=8+9*carry (((e))) ((((E)))-k) ∧ carry (((e))) (k+1)=carry (((e))) ((((E)))-k)) ∧
    k<((selected)) ∧ ((selected))-k<((selected))-j)) ∧
  ((i)+2<(selected) → (u) ((i)+2)=7 →
    let j := (i)+2
    let k := j+1
    let T := nextColumns (u) (L)
    let R := nextColumns T (L)
    let Q := nextColumns R (L)
    (let k := (j)+1
  let T := nextColumns ((u)) ((L))
  let R := nextColumns T ((L))
  let Q := nextColumns R ((L))
  ((u)) (j)=7 ∧ T (j)=14 ∧ R (j)=9 ∧ Q (j)=9 ∧ k<((E)) ∧
  ((e)) (j)=4+9*carry ((e)) (((E))-(j)) ∧ carry ((e)) k=carry ((e)) (((E))-(j)) ∧
  carry ((u)) k=0 ∧ carry T k=1 ∧ carry R k=1 ∧
  carry ((u)) (((L))-k)=0 ∧ carry T (((L))-k)=1 ∧ carry R (((L))-k)=0 ∧
  ((((((u)) k))=5 ∧ ((T k))=11 ∧ ((R k))=4 ∧ ((Q k))=9 ∧ ((carry ((u)) (((L))-(k+1))))=1 ∧ ((carry T (((L))-(k+1))))=1 ∧ ((carry R (((L))-(k+1))))=0) ∨
  (((((u)) k))=7 ∧ ((T k))=14 ∧ ((R k))=9 ∧ ((Q k))=9 ∧ ((carry ((u)) (((L))-(k+1))))=0 ∧ ((carry T (((L))-(k+1))))=0 ∧ ((carry R (((L))-(k+1))))=0) ∨
  (((((u)) k))=5 ∧ ((T k))=11 ∧ ((R k))=4 ∧ ((Q k))=10 ∧ ((carry ((u)) (((L))-(k+1))))=1 ∧ ((carry T (((L))-(k+1))))=1 ∧ ((carry R (((L))-(k+1))))=1) ∨
  (((((u)) k))=6 ∧ ((T k))=12 ∧ ((R k))=5 ∧ ((Q k))=11 ∧ ((carry ((u)) (((L))-(k+1))))=0 ∧ ((carry T (((L))-(k+1))))=0 ∧ ((carry R (((L))-(k+1))))=0) ∨
  (((((u)) k))=6 ∧ ((T k))=12 ∧ ((R k))=6 ∧ ((Q k))=14 ∧ ((carry ((u)) (((L))-(k+1))))=0 ∧ ((carry T (((L))-(k+1))))=1 ∧ ((carry R (((L))-(k+1))))=1)) ∧
  ((e)) k=(((u)) k-4)+9*carry ((e)) (((E))-k) ∧ carry ((e)) (k+1)=carry ((e)) (((E))-k) ∧
  carry ((u)) (k+1)=((u)) k/10 ∧ carry T (k+1)=(T k+1)/10 ∧
  carry R (k+1)=(R k+1)/10) ∧ k≤(selected) ∧ (selected)-k<(selected)-j ∧
    ((k<(selected) ∧ (u) k=7 ∧ T k=14 ∧ R k=9 ∧ Q k=9 ∧
        carry (u) ((L)-(k+1))=0 ∧ carry T ((L)-(k+1))=0 ∧ carry R ((L)-(k+1))=0 ∧
        carry (u) (k+1)=0 ∧ carry T (k+1)=1 ∧ carry R (k+1)=1 ∧
        (e) k=3+9*carry (e) ((E)-k) ∧ carry (e) (k+1)=carry (e) ((E)-k)) ∨
     (k=(selected) ∧ (((((u) k))=5 ∧ ((T k))=11 ∧ ((R k))=4 ∧ ((Q k))=10 ∧ ((carry (u) ((L)-(k+1))))=1 ∧ ((carry T ((L)-(k+1))))=1 ∧ ((carry R ((L)-(k+1))))=1) ∨
  ((((u) k))=6 ∧ ((T k))=12 ∧ ((R k))=5 ∧ ((Q k))=11 ∧ ((carry (u) ((L)-(k+1))))=0 ∧ ((carry T ((L)-(k+1))))=0 ∧ ((carry R ((L)-(k+1))))=0) ∨
  ((((u) k))=6 ∧ ((T k))=12 ∧ ((R k))=6 ∧ ((Q k))=14 ∧ ((carry (u) ((L)-(k+1))))=0 ∧ ((carry T ((L)-(k+1))))=1 ∧ ((carry R ((L)-(k+1))))=1)))))) := by
  simpa only [SevenSelectedProgress,ThreeFourNineSelectedProgress,ThreeSelectedProgress,EightSelectedProgress,EightAncestor,BoundaryRows,CurrentSelectedRows,EightDepartureProfile,DepartureRows,DepartureSelectedRows,ThreeAdvanceProfile,ThreeNextRows,ThreeStrictRows,ThreeExitRows,OneTenOneOneZeroNineProfile,SevenAdvanceProfile,SevenNextRows,SevenExitRows] using (P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance.selected_eight_three_seven_advance e u E L start i selected he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hMatched hEight hFirst hStart hBetween hSelectedL hExit hPrefix)

#print axioms P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance.actual_low_zero_one_one_back_zero_one_zero
#print axioms P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance.actual_low_zero_one_zero_back_one_one_small
#print axioms P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance.physical_seven_advance
#print axioms P196.Direct196Nongrowth.OneLowTwoBackSevenAdvance.selected_eight_three_seven_advance
