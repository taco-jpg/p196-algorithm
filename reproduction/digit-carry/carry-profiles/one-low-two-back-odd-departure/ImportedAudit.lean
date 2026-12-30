import P196.DigitCarry.CarryProfiles.OneLowTwoBackOddDeparture
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (e u : Nat → Nat) (E L i : Nat)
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

    (hNine : nextColumns (nextColumns (nextColumns u L) L) L i=9) :
    u i≠6 := by
  exact (physical_matched_one_no_six e u E L i he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hELow hNine)

example
    (e u : Nat → Nat) (E L i : Nat)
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

    (hNine : nextColumns (nextColumns (nextColumns u L) L) L i=9)
    (hFour : u i=4)
    (hNextCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q (i+1)=9 ∨ Q (i+1)=10 ∨ Q (i+1)=11 ∨ Q (i+1)=14) :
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
) := by
  simpa only [FourFollowing,FourNextRows] using (physical_matched_one_four_following e u E L i he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hELow hNine hFour hNextCover)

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

    (hFour : u i=4) (hBefore : i<selected) (hSelectedRoom : selected<L)
    (hPrefix : ∀ j, i≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
    let j := i+1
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
    (((u j))=9 ∧ ((T j))=18 ∧ ((R j))=17 ∧ ((Q j))=14 ∧ ((carry u (L-(j+1))))=0 ∧ ((carry T (L-(j+1))))=1 ∧ ((carry R (L-(j+1))))=0)))) := by
  simpa only [FourFollowing,FourNextRows,FourNextStrictRows,FourNextExitRows] using (selected_matched_one_four_following e u E L i selected he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hELow hFour hBefore hSelectedRoom hPrefix hExit)

#print axioms physical_matched_one_no_six
#print axioms physical_matched_one_four_following
#print axioms selected_matched_one_four_following
