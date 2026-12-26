import P196.DigitCarry.CarryProfiles.OneLowTwoBackNineCorridor
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackNineCorridor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example (e u : Nat → Nat) (E L i base : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hBase : base=1 ∨ base=8)
    (hFrame : (e ((i)-1)=(base)+9*carry e (E-((i)-1)) ∧ carry e (i)=carry e (E-((i)-1)) ∧ carry u (i)=1 ∧ carry u (L-(i))=0 ∧ carry (nextColumns u L) (i)=0 ∧ carry (nextColumns u L) (L-(i))=1 ∧ carry (nextColumns (nextColumns u L) L) (i)=0 ∧ carry (nextColumns (nextColumns u L) L) (L-(i))=1))
    (hNine : u i=9)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L i=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=14) :
    nextColumns (nextColumns (nextColumns u L) L) L i=9 ∧
    nextColumns u L i=9 ∧ nextColumns (nextColumns u L) L i=9 ∧
    (e ((i+1)-1)=(9-base)+9*carry e (E-((i+1)-1)) ∧ carry e (i+1)=carry e (E-((i+1)-1)) ∧ carry u (i+1)=1 ∧ carry u (L-(i+1))=0 ∧ carry (nextColumns u L) (i+1)=0 ∧ carry (nextColumns u L) (L-(i+1))=1 ∧ carry (nextColumns (nextColumns u L) L) (i+1)=0 ∧ carry (nextColumns (nextColumns u L) L) (L-(i+1))=1) := by
  exact nine_step e u E L i base he hu hEL heg heu hi0 hi hU0 hT0 hR0 hBase hFrame hNine hCover
#print axioms P196.Direct196Nongrowth.OneLowTwoBackNineCorridor.nine_step

example (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hRoom : i+1<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hFrame : (e ((i)-1)=(8)+9*carry e (E-((i)-1)) ∧ carry e (i)=carry e (E-((i)-1)) ∧ carry u (i)=1 ∧ carry u (L-(i))=0 ∧ carry (nextColumns u L) (i)=0 ∧ carry (nextColumns u L) (L-(i))=1 ∧ carry (nextColumns (nextColumns u L) L) (i)=0 ∧ carry (nextColumns (nextColumns u L) L) (L-(i))=1))
    (hNine : u i=9) (hNextNine : u (i+1)=9)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L i=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L i=14)
    (hNextCover : nextColumns (nextColumns (nextColumns u L) L) L (i+1)=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L (i+1)=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L (i+1)=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L (i+1)=14) :
    nextColumns (nextColumns (nextColumns u L) L) L i=9 ∧
    nextColumns (nextColumns (nextColumns u L) L) L (i+1)=9 ∧
    e i=1+9*carry e (E-i) ∧
    (e ((i+2)-1)=(8)+9*carry e (E-((i+2)-1)) ∧ carry e (i+2)=carry e (E-((i+2)-1)) ∧ carry u (i+2)=1 ∧ carry u (L-(i+2))=0 ∧ carry (nextColumns u L) (i+2)=0 ∧ carry (nextColumns u L) (L-(i+2))=1 ∧ carry (nextColumns (nextColumns u L) L) (i+2)=0 ∧ carry (nextColumns (nextColumns u L) L) (L-(i+2))=1) := by
  exact two_nine_return e u E L i he hu hEL heg heu hi0 hRoom hU0 hT0 hR0 hFrame hNine hNextNine hCover hNextCover
#print axioms P196.Direct196Nongrowth.OneLowTwoBackNineCorridor.two_nine_return

example (e u : Nat → Nat) (E L start selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hStart0 : 0<start) (hStartSelected : start≤selected)
    (hSelectedRoom : selected<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hFrame : (e ((start)-1)=(8)+9*carry e (E-((start)-1)) ∧ carry e (start)=carry e (E-((start)-1)) ∧ carry u (start)=1 ∧ carry u (L-(start))=0 ∧ carry (nextColumns u L) (start)=0 ∧ carry (nextColumns u L) (L-(start))=1 ∧ carry (nextColumns (nextColumns u L) L) (start)=0 ∧ carry (nextColumns (nextColumns u L) L) (L-(start))=1))
    (hBefore : ∀ j, start≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hSelected : nextColumns (nextColumns (nextColumns u L) L) L selected=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    ∃ j b, start≤j ∧ j≤selected ∧ (b=1 ∨ b=8) ∧ (e ((j)-1)=(b)+9*carry e (E-((j)-1)) ∧ carry e (j)=carry e (E-((j)-1)) ∧ carry u (j)=1 ∧ carry u (L-(j))=0 ∧ carry (nextColumns u L) (j)=0 ∧ carry (nextColumns u L) (L-(j))=1 ∧ carry (nextColumns (nextColumns u L) L) (j)=0 ∧ carry (nextColumns (nextColumns u L) L) (L-(j))=1) ∧
      u j≠9 ∧ (∀ k, start≤k → k<j → u k=9) ∧
      (u j=4 ∨ u j=6 ∨ u j=8) ∧
      (b=8 → u j=8) ∧ (j=selected → u j=8) ∧
      (j<selected → Q j=9) ∧
      ((u j=4 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1) ∨
      (u j=6 ∧ T j=14 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1) ∨
      (u j=8 ∧ T j=17 ∧ R j=14 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=0 ∧ carry R (L-(j+1))=1) ∨
      (u j=8 ∧ T j=17 ∧ R j=15 ∧ Q j=10 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0) ∨
      (u j=8 ∧ T j=17 ∧ R j=15 ∧ Q j=11 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1) ∨
      (u j=8 ∧ T j=18 ∧ R j=17 ∧ Q j=14 ∧ carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=0) ∨
      (u j=9 ∧ T j=9 ∧ R j=9 ∧ Q j=9 ∧ carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1)) := by
  exact first_non_nine_same_selected e u E L start selected he hu hEL heg heu hStart0 hStartSelected hSelectedRoom hU0 hT0 hR0 hFrame hBefore hSelected
#print axioms P196.Direct196Nongrowth.OneLowTwoBackNineCorridor.first_non_nine_same_selected

