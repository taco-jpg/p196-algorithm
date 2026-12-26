import P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hRoom : i+1<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hFrame : (  e ((i)-1)=(1)+9*carry e (E-((i)-1)) ∧
  carry e (i)=carry e (E-((i)-1)) ∧
  carry u (i)=1 ∧ carry u (L-(i))=0 ∧
  carry (nextColumns u L) (i)=0 ∧ carry (nextColumns u L) (L-(i))=1 ∧
  carry (nextColumns (nextColumns u L) L) (i)=0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(i))=1))
    (hNine : nextColumns (nextColumns (nextColumns u L) L) L i=9)
    (hNextCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q (i+1)=9 ∨ Q (i+1)=10 ∨ Q (i+1)=11 ∨ Q (i+1)=14) :
    u i≠8 := by
  exact physical_matched_one_no_eight e u E L i he hu hEL heg heu hi0 hRoom hU0 hT0 hR0 hFrame hNine hNextCover

#print axioms physical_matched_one_no_eight

example
    (e u : Nat → Nat) (E L start selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hStart0 : 0<start) (hStartSelected : start≤selected)
    (hSelectedRoom : selected<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hFrame : (  e ((start)-1)=(8)+9*carry e (E-((start)-1)) ∧
  carry e (start)=carry e (E-((start)-1)) ∧
  carry u (start)=1 ∧ carry u (L-(start))=0 ∧
  carry (nextColumns u L) (start)=0 ∧ carry (nextColumns u L) (L-(start))=1 ∧
  carry (nextColumns (nextColumns u L) L) (start)=0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(start))=1))
    (hBefore : ∀ j, start≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hSelected : nextColumns (nextColumns (nextColumns u L) L) L selected=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    ∃ j b, start≤j ∧ j≤selected ∧ (b=1 ∨ b=8) ∧ (  e ((j)-1)=(b)+9*carry e (E-((j)-1)) ∧
  carry e (j)=carry e (E-((j)-1)) ∧
  carry u (j)=1 ∧ carry u (L-(j))=0 ∧
  carry (nextColumns u L) (j)=0 ∧ carry (nextColumns u L) (L-(j))=1 ∧
  carry (nextColumns (nextColumns u L) L) (j)=0 ∧
  carry (nextColumns (nextColumns u L) L) (L-(j))=1) ∧
      u j≠9 ∧ (∀ k, start≤k → k<j → u k=9) ∧
      (u j=4 ∨ u j=6 ∨ u j=8) ∧
      (b=8 → u j=8) ∧ (j=selected → u j=8) ∧
      (j<selected → Q j=9) ∧
      (  ((u j)=4 ∧ (T j)=9 ∧ (R j)=9 ∧ (Q j)=9 ∧ (carry u (L-(j+1)))=0 ∧ (carry T (L-(j+1)))=1 ∧ (carry R (L-(j+1)))=1) ∨
  ((u j)=6 ∧ (T j)=14 ∧ (R j)=9 ∧ (Q j)=9 ∧ (carry u (L-(j+1)))=1 ∧ (carry T (L-(j+1)))=1 ∧ (carry R (L-(j+1)))=1) ∨
  ((u j)=8 ∧ (T j)=17 ∧ (R j)=14 ∧ (Q j)=9 ∧ (carry u (L-(j+1)))=0 ∧ (carry T (L-(j+1)))=0 ∧ (carry R (L-(j+1)))=1) ∨
  ((u j)=8 ∧ (T j)=17 ∧ (R j)=15 ∧ (Q j)=10 ∧ (carry u (L-(j+1)))=0 ∧ (carry T (L-(j+1)))=1 ∧ (carry R (L-(j+1)))=0) ∨
  ((u j)=8 ∧ (T j)=17 ∧ (R j)=15 ∧ (Q j)=11 ∧ (carry u (L-(j+1)))=0 ∧ (carry T (L-(j+1)))=1 ∧ (carry R (L-(j+1)))=1) ∨
  ((u j)=8 ∧ (T j)=18 ∧ (R j)=17 ∧ (Q j)=14 ∧ (carry u (L-(j+1)))=1 ∧ (carry T (L-(j+1)))=1 ∧ (carry R (L-(j+1)))=0) ∨
  ((u j)=9 ∧ (T j)=9 ∧ (R j)=9 ∧ (Q j)=9 ∧ (carry u (L-(j+1)))=0 ∧ (carry T (L-(j+1)))=1 ∧ (carry R (L-(j+1)))=1)) ∧
      ((j<selected ∧ b=8 ∧ u j=8) ∨
       (j<selected ∧ b=1 ∧ u j=4) ∨
       (j=selected ∧ u j=8)) := by
  exact first_non_nine_reduced e u E L start selected he hu hEL heg heu hStart0 hStartSelected hSelectedRoom hU0 hT0 hR0 hFrame hBefore hSelected

#print axioms first_non_nine_reduced
