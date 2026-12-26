import P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hULow : carry u i = 0) (hUBack : carry u (L-i) = 1)
    (hTLow : carry (nextColumns u L) i = 0)
    (hTBack : carry (nextColumns u L) (L-i) = 1)
    (hRLow : carry (nextColumns (nextColumns u L) L) i = 0)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i) = 1)
    (hUpper : u i ≤ 11) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
    carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=1 ∧
    carry u (i+1)=0 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0 := by
  exact actual_low_zero_zero_zero_back_one_one_one u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack hUpper

#print axioms actual_low_zero_zero_zero_back_one_one_one

example
    (e u : Nat → Nat) (E L i selected : Nat)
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
  (let j := i+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (i<selected ∧ selected<L ∧
      (∀ k, i≤k → k<selected → Q k=9) ∧
      (Q selected=10 ∨ Q selected=11 ∨ Q selected=14)) ∧
    (
  let j := i+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  e i=3+9*carry e (E-i) ∧ carry e j=carry e (E-i) ∧
  j<E ∧
  ((((u j))=4 ∧ ((T j))=9 ∧ ((R j))=9 ∧ ((Q j))=9 ∧ ((carry u (L-(j+1))))=1 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=1) ∨
    (((u j))=7 ∧ ((T j))=14 ∧ ((R j))=9 ∧ ((Q j))=9 ∧ ((carry u (L-(j+1))))=0 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=1) ∨
    (((u j))=8 ∧ ((T j))=17 ∧ ((R j))=14 ∧ ((Q j))=9 ∧ ((carry u (L-(j+1))))=1 ∧ ((carry T (L-(j+1))))=0 ∧ ((carry R (L-(j+1))))=1) ∨
    (((u j))=8 ∧ ((T j))=17 ∧ ((R j))=15 ∧ ((Q j))=10 ∧ ((carry u (L-(j+1))))=1 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=0) ∨
    (((u j))=8 ∧ ((T j))=17 ∧ ((R j))=15 ∧ ((Q j))=11 ∧ ((carry u (L-(j+1))))=1 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=1) ∨
    (((u j))=9 ∧ ((T j))=18 ∧ ((R j))=17 ∧ ((Q j))=14 ∧ ((carry u (L-(j+1))))=0 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=0)) ∧
  e j=(u j-3)+9*carry e (E-j) ∧
  carry e (j+1)=carry e (E-j) ∧
  carry u (j+1)=u j/10 ∧
  carry T (j+1)=T j/10 ∧ carry R (j+1)=R j/10
) ∧
    ((j<selected ∧ Q j=9 ∧
        ((((u j))=4 ∧ ((T j))=9 ∧ ((R j))=9 ∧ ((carry u (L-(j+1))))=1 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=1) ∨
    (((u j))=7 ∧ ((T j))=14 ∧ ((R j))=9 ∧ ((carry u (L-(j+1))))=0 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=1) ∨
    (((u j))=8 ∧ ((T j))=17 ∧ ((R j))=14 ∧ ((carry u (L-(j+1))))=1 ∧ ((carry T (L-(j+1))))=0 ∧ ((carry R (L-(j+1))))=1))) ∨
     (j=selected ∧
        ((((u j))=8 ∧ ((T j))=17 ∧ ((R j))=15 ∧ ((Q j))=10 ∧ ((carry u (L-(j+1))))=1 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=0) ∨
    (((u j))=8 ∧ ((T j))=17 ∧ ((R j))=15 ∧ ((Q j))=11 ∧ ((carry u (L-(j+1))))=1 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=1) ∨
    (((u j))=9 ∧ ((T j))=18 ∧ ((R j))=17 ∧ ((Q j))=14 ∧ ((carry u (L-(j+1))))=0 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=0))))) ∧
  (u (i+1)=4 → (  let j := i+1
  let k := j+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  j<selected ∧ k<selected ∧ k<E ∧ selected-k<selected-i ∧
  u k≤11 ∧ u k=9 ∧ T k=9 ∧ R k=9 ∧ Q k=9 ∧
  carry u (L-(k+1))=1 ∧ carry T (L-(k+1))=1 ∧ carry R (L-(k+1))=1 ∧
  carry u (k+1)=0 ∧ carry T (k+1)=0 ∧ carry R (k+1)=0 ∧
  e j=1+9*carry e (E-j) ∧ carry e k=carry e (E-j) ∧
  e k=8+9*carry e (E-k) ∧ carry e (k+1)=carry e (E-k))) := by
  exact selected_odd_four_four_nine e u E L i selected he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hELow hFour hBefore hSelectedRoom hPrefix hExit

#print axioms selected_odd_four_four_nine
