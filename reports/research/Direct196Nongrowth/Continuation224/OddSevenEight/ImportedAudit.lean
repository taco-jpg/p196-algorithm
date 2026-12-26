import P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine
open P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight
set_option autoImplicit false

example (u : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14) :
    (let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  (((((u) (i)))=7 ∧ ((T (i)))=14 ∧ ((R (i)))=9 ∧ ((Q (i)))=9 ∧ ((carry (u) ((L)-((i)+1))))=0 ∧ ((carry T ((L)-((i)+1))))=0 ∧ ((carry R ((L)-((i)+1))))=1) ∨
  ((((u) (i)))=8 ∧ ((T (i)))=16 ∧ ((R (i)))=14 ∧ ((Q (i)))=9 ∧ ((carry (u) ((L)-((i)+1))))=0 ∧ ((carry T ((L)-((i)+1))))=1 ∧ ((carry R ((L)-((i)+1))))=1) ∨
  ((((u) (i)))=8 ∧ ((T (i)))=17 ∧ ((R (i)))=15 ∧ ((Q (i)))=10 ∧ ((carry (u) ((L)-((i)+1))))=1 ∧ ((carry T ((L)-((i)+1))))=0 ∧ ((carry R ((L)-((i)+1))))=0) ∨
  ((((u) (i)))=8 ∧ ((T (i)))=17 ∧ ((R (i)))=15 ∧ ((Q (i)))=11 ∧ ((carry (u) ((L)-((i)+1))))=1 ∧ ((carry T ((L)-((i)+1))))=0 ∧ ((carry R ((L)-((i)+1))))=1) ∨
  ((((u) (i)))=9 ∧ ((T (i)))=18 ∧ ((R (i)))=17 ∧ ((Q (i)))=14 ∧ ((carry (u) ((L)-((i)+1))))=0 ∧ ((carry T ((L)-((i)+1))))=0 ∧ ((carry R ((L)-((i)+1))))=0)) ∧
  carry (u) ((i)+1)=(u) (i)/10 ∧
  carry T ((i)+1)=(T (i)+1)/10 ∧ carry R ((i)+1)=R (i)/10) := by
  simpa only [OddSevenPoint,OddSevenNextRows] using (P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight.actual_low_zero_one_zero_back_zero_one_one u L i hu hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover)

example (u : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=1)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) i=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14) :
    (let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  (((((u) (i)))=13 ∧ ((T (i)))=6 ∧ ((R (i)))=14 ∧ ((Q (i)))=9 ∧ ((carry (u) ((L)-((i)+1))))=0 ∧ ((carry T ((L)-((i)+1))))=1 ∧ ((carry R ((L)-((i)+1))))=0) ∨
  ((((u) (i)))=13 ∧ ((T (i)))=6 ∧ ((R (i)))=14 ∧ ((Q (i)))=10 ∧ ((carry (u) ((L)-((i)+1))))=0 ∧ ((carry T ((L)-((i)+1))))=1 ∧ ((carry R ((L)-((i)+1))))=1) ∨
  ((((u) (i)))=13 ∧ ((T (i)))=7 ∧ ((R (i)))=15 ∧ ((Q (i)))=11 ∧ ((carry (u) ((L)-((i)+1))))=1 ∧ ((carry T ((L)-((i)+1))))=0 ∧ ((carry R ((L)-((i)+1))))=0) ∨
  ((((u) (i)))=13 ∧ ((T (i)))=7 ∧ ((R (i)))=16 ∧ ((Q (i)))=14 ∧ ((carry (u) ((L)-((i)+1))))=1 ∧ ((carry T ((L)-((i)+1))))=1 ∧ ((carry R ((L)-((i)+1))))=1)) ∧
  carry (u) ((i)+1)=(u) (i)/10 ∧
  carry T ((i)+1)=(T (i)+1)/10 ∧ carry R ((i)+1)=(R (i)+1)/10) := by
  simpa only [OddEightPoint,OddEightNextRows] using (P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight.actual_low_zero_one_one_back_one_zero_one u L i hu hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover)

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
  ((let j := i+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (i<selected ∧ selected<L ∧
      (∀ k, i≤k → k<selected → Q k=9) ∧
      (Q selected=10 ∨ Q selected=11 ∨ Q selected=14)) ∧
    (let j := (i)+1
  let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  (e) (i)=3+9*carry (e) ((E)-(i)) ∧ carry (e) j=carry (e) ((E)-(i)) ∧
  j<(E) ∧
  (((((u) j))=4 ∧ ((T j))=9 ∧ ((R j))=9 ∧ ((Q j))=9 ∧ ((carry (u) ((L)-(j+1))))=1 ∧ ((carry T ((L)-(j+1))))=1 ∧ ((carry R ((L)-(j+1))))=1) ∨
  ((((u) j))=7 ∧ ((T j))=14 ∧ ((R j))=9 ∧ ((Q j))=9 ∧ ((carry (u) ((L)-(j+1))))=0 ∧ ((carry T ((L)-(j+1))))=1 ∧ ((carry R ((L)-(j+1))))=1) ∨
  ((((u) j))=8 ∧ ((T j))=17 ∧ ((R j))=14 ∧ ((Q j))=9 ∧ ((carry (u) ((L)-(j+1))))=1 ∧ ((carry T ((L)-(j+1))))=0 ∧ ((carry R ((L)-(j+1))))=1) ∨
  ((((u) j))=8 ∧ ((T j))=17 ∧ ((R j))=15 ∧ ((Q j))=10 ∧ ((carry (u) ((L)-(j+1))))=1 ∧ ((carry T ((L)-(j+1))))=1 ∧ ((carry R ((L)-(j+1))))=0) ∨
  ((((u) j))=8 ∧ ((T j))=17 ∧ ((R j))=15 ∧ ((Q j))=11 ∧ ((carry (u) ((L)-(j+1))))=1 ∧ ((carry T ((L)-(j+1))))=1 ∧ ((carry R ((L)-(j+1))))=1) ∨
  ((((u) j))=9 ∧ ((T j))=18 ∧ ((R j))=17 ∧ ((Q j))=14 ∧ ((carry (u) ((L)-(j+1))))=0 ∧ ((carry T ((L)-(j+1))))=1 ∧ ((carry R ((L)-(j+1))))=0)) ∧
  (e) j=((u) j-3)+9*carry (e) ((E)-j) ∧
  carry (e) (j+1)=carry (e) ((E)-j) ∧
  carry (u) (j+1)=(u) j/10 ∧
  carry T (j+1)=T j/10 ∧ carry R (j+1)=R j/10) ∧
    ((j<selected ∧ Q j=9 ∧
        ((((u j))=4 ∧ ((T j))=9 ∧ ((R j))=9 ∧ ((carry u (L-(j+1))))=1 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=1) ∨
  (((u j))=7 ∧ ((T j))=14 ∧ ((R j))=9 ∧ ((carry u (L-(j+1))))=0 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=1) ∨
  (((u j))=8 ∧ ((T j))=17 ∧ ((R j))=14 ∧ ((carry u (L-(j+1))))=1 ∧ ((carry T (L-(j+1))))=0 ∧ ((carry R (L-(j+1))))=1))) ∨
     (j=selected ∧
        ((((u j))=8 ∧ ((T j))=17 ∧ ((R j))=15 ∧ ((Q j))=10 ∧ ((carry u (L-(j+1))))=1 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=0) ∨
  (((u j))=8 ∧ ((T j))=17 ∧ ((R j))=15 ∧ ((Q j))=11 ∧ ((carry u (L-(j+1))))=1 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=1) ∨
  (((u j))=9 ∧ ((T j))=18 ∧ ((R j))=17 ∧ ((Q j))=14 ∧ ((carry u (L-(j+1))))=0 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=0))))) ∧
  (u (i+1)=4 → (let j := (i)+1
  let k := j+1
  let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  j<(selected) ∧ k<(selected) ∧ k<(E) ∧ (selected)-k<(selected)-(i) ∧
  (u) k≤11 ∧ (u) k=9 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧
  carry (u) ((L)-(k+1))=1 ∧ carry T ((L)-(k+1))=1 ∧ carry R ((L)-(k+1))=1 ∧
  carry (u) (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=0 ∧
  (e) j=1+9*carry (e) ((E)-j) ∧ carry (e) k=carry (e) ((E)-j) ∧
  (e) k=8+9*carry (e) ((E)-k) ∧ carry (e) (k+1)=carry (e) ((E)-k)))) ∧
  (u (i+1)=7 → (let j := (i)+1
  let k := j+1
  let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  j<(selected) ∧ k≤(selected) ∧ k<(E) ∧ (selected)-k<(selected)-(i) ∧
  (u) j=7 ∧ T j=14 ∧ R j=9 ∧ Q j=9 ∧
  carry (u) k=0 ∧ carry T k=1 ∧ carry R k=0 ∧
  carry (u) ((L)-k)=0 ∧ carry T ((L)-k)=1 ∧ carry R ((L)-k)=1 ∧
  (e) j=4+9*carry (e) ((E)-j) ∧ carry (e) k=carry (e) ((E)-j) ∧
  7≤(u) k ∧ (u) k≤9 ∧ (let T := nextColumns ((u)) ((L))
  let R := nextColumns T ((L))
  let Q := nextColumns R ((L))
  ((((((u)) (k)))=7 ∧ ((T (k)))=14 ∧ ((R (k)))=9 ∧ ((Q (k)))=9 ∧ ((carry ((u)) (((L))-((k)+1))))=0 ∧ ((carry T (((L))-((k)+1))))=0 ∧ ((carry R (((L))-((k)+1))))=1) ∨
  (((((u)) (k)))=8 ∧ ((T (k)))=16 ∧ ((R (k)))=14 ∧ ((Q (k)))=9 ∧ ((carry ((u)) (((L))-((k)+1))))=0 ∧ ((carry T (((L))-((k)+1))))=1 ∧ ((carry R (((L))-((k)+1))))=1) ∨
  (((((u)) (k)))=8 ∧ ((T (k)))=17 ∧ ((R (k)))=15 ∧ ((Q (k)))=10 ∧ ((carry ((u)) (((L))-((k)+1))))=1 ∧ ((carry T (((L))-((k)+1))))=0 ∧ ((carry R (((L))-((k)+1))))=0) ∨
  (((((u)) (k)))=8 ∧ ((T (k)))=17 ∧ ((R (k)))=15 ∧ ((Q (k)))=11 ∧ ((carry ((u)) (((L))-((k)+1))))=1 ∧ ((carry T (((L))-((k)+1))))=0 ∧ ((carry R (((L))-((k)+1))))=1) ∨
  (((((u)) (k)))=9 ∧ ((T (k)))=18 ∧ ((R (k)))=17 ∧ ((Q (k)))=14 ∧ ((carry ((u)) (((L))-((k)+1))))=0 ∧ ((carry T (((L))-((k)+1))))=0 ∧ ((carry R (((L))-((k)+1))))=0)) ∧
  carry ((u)) ((k)+1)=((u)) (k)/10 ∧
  carry T ((k)+1)=(T (k)+1)/10 ∧ carry R ((k)+1)=R (k)/10) ∧
  (e) k=((u) k-4)+9*carry (e) ((E)-k) ∧ carry (e) (k+1)=carry (e) ((E)-k) ∧
  ((k<(selected) ∧ Q k=9 ∧ ((u) k=7 ∨ (u) k=8)) ∨
    (k=(selected) ∧
      (((u) k=8 ∧ Q k=10) ∨ ((u) k=8 ∧ Q k=11) ∨ ((u) k=9 ∧ Q k=14)))))) ∧
  (i+1<selected → u (i+1)=8 → (let j := (i)+1
  let k := j+1
  let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  j<(selected) ∧ k≤(selected) ∧ k<(E) ∧ (selected)-k<(selected)-(i) ∧
  (u) j=8 ∧ T j=17 ∧ R j=14 ∧ Q j=9 ∧
  carry (u) k=0 ∧ carry T k=1 ∧ carry R k=1 ∧
  carry (u) ((L)-k)=1 ∧ carry T ((L)-k)=0 ∧ carry R ((L)-k)=1 ∧
  (e) j=5+9*carry (e) ((E)-j) ∧ carry (e) k=carry (e) ((E)-j) ∧
  (u) k=13 ∧ (let T := nextColumns ((u)) ((L))
  let R := nextColumns T ((L))
  let Q := nextColumns R ((L))
  ((((((u)) (k)))=13 ∧ ((T (k)))=6 ∧ ((R (k)))=14 ∧ ((Q (k)))=9 ∧ ((carry ((u)) (((L))-((k)+1))))=0 ∧ ((carry T (((L))-((k)+1))))=1 ∧ ((carry R (((L))-((k)+1))))=0) ∨
  (((((u)) (k)))=13 ∧ ((T (k)))=6 ∧ ((R (k)))=14 ∧ ((Q (k)))=10 ∧ ((carry ((u)) (((L))-((k)+1))))=0 ∧ ((carry T (((L))-((k)+1))))=1 ∧ ((carry R (((L))-((k)+1))))=1) ∨
  (((((u)) (k)))=13 ∧ ((T (k)))=7 ∧ ((R (k)))=15 ∧ ((Q (k)))=11 ∧ ((carry ((u)) (((L))-((k)+1))))=1 ∧ ((carry T (((L))-((k)+1))))=0 ∧ ((carry R (((L))-((k)+1))))=0) ∨
  (((((u)) (k)))=13 ∧ ((T (k)))=7 ∧ ((R (k)))=16 ∧ ((Q (k)))=14 ∧ ((carry ((u)) (((L))-((k)+1))))=1 ∧ ((carry T (((L))-((k)+1))))=1 ∧ ((carry R (((L))-((k)+1))))=1)) ∧
  carry ((u)) ((k)+1)=((u)) (k)/10 ∧
  carry T ((k)+1)=(T (k)+1)/10 ∧ carry R ((k)+1)=(R (k)+1)/10) ∧
  (e) k=8+9*carry (e) ((E)-k) ∧ carry (e) (k+1)=carry (e) ((E)-k) ∧
  (((e) k=8 ∧ carry (e) ((E)-k)=0 ∧ carry (e) (k+1)=0) ∨
    ((e) k=17 ∧ carry (e) ((E)-k)=1 ∧ carry (e) (k+1)=1)) ∧
  ((k<(selected) ∧ Q k=9) ∨
    (k=(selected) ∧ (Q k=10 ∨ Q k=11 ∨ Q k=14))))) := by
  simpa only [FourFollowing,FourNextRows,FourNextStrictRows,FourNextExitRows,OddFourFourNineProgress,OddSevenFollowing,OddSevenPoint,OddSevenNextRows,OddEightFollowing,OddEightPoint,OddEightNextRows] using (P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight.selected_odd_seven_eight_following e u E L i selected he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hELow hFour hBefore hSelectedRoom hPrefix hExit)

#print axioms P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight.actual_low_zero_one_zero_back_zero_one_one
#print axioms P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight.actual_low_zero_one_one_back_one_zero_one
#print axioms P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight.selected_odd_seven_eight_following
