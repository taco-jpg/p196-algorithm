import P196.DigitCarry.CarryProfiles.OneLowTwoBackBoundary
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example (x y z q eta theta phi : Nat)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hXBack : 0=(x+eta)/10)
    (hYBack : 1=(y+theta)/10)
    (hZBack : 1=(z+phi)/10)
    (hY : y=(x+1)%10+(x+eta)%10)
    (hZ : z=y%10+(y+theta)%10)
    (hQ : q=z%10+(z+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    (((x)=4 ∧ (y)=9 ∧ (z)=9 ∧ (q)=9 ∧ (eta)=0 ∧ (theta)=1 ∧ (phi)=1) ∨
    ((x)=6 ∧ (y)=14 ∧ (z)=9 ∧ (q)=9 ∧ (eta)=1 ∧ (theta)=1 ∧ (phi)=1) ∨
    ((x)=8 ∧ (y)=17 ∧ (z)=14 ∧ (q)=9 ∧ (eta)=0 ∧ (theta)=0 ∧ (phi)=1) ∨
    ((x)=8 ∧ (y)=17 ∧ (z)=15 ∧ (q)=10 ∧ (eta)=0 ∧ (theta)=1 ∧ (phi)=0) ∨
    ((x)=8 ∧ (y)=17 ∧ (z)=15 ∧ (q)=11 ∧ (eta)=0 ∧ (theta)=1 ∧ (phi)=1) ∨
    ((x)=8 ∧ (y)=18 ∧ (z)=17 ∧ (q)=14 ∧ (eta)=1 ∧ (theta)=1 ∧ (phi)=0) ∨
    ((x)=9 ∧ (y)=9 ∧ (z)=9 ∧ (q)=9 ∧ (eta)=0 ∧ (theta)=1 ∧ (phi)=1)) := by
  simpa only [BoundaryRows] using (scalar_boundary_rows x y z q eta theta phi hEta hTheta hPhi hXBack hYBack hZBack hY hZ hQ hCover)

#print axioms scalar_boundary_rows

example (x y z q eta theta phi : Nat)
    (hRows : (((x)=4 ∧ (y)=9 ∧ (z)=9 ∧ (q)=9 ∧ (eta)=0 ∧ (theta)=1 ∧ (phi)=1) ∨
    ((x)=6 ∧ (y)=14 ∧ (z)=9 ∧ (q)=9 ∧ (eta)=1 ∧ (theta)=1 ∧ (phi)=1) ∨
    ((x)=8 ∧ (y)=17 ∧ (z)=14 ∧ (q)=9 ∧ (eta)=0 ∧ (theta)=0 ∧ (phi)=1) ∨
    ((x)=8 ∧ (y)=17 ∧ (z)=15 ∧ (q)=10 ∧ (eta)=0 ∧ (theta)=1 ∧ (phi)=0) ∨
    ((x)=8 ∧ (y)=17 ∧ (z)=15 ∧ (q)=11 ∧ (eta)=0 ∧ (theta)=1 ∧ (phi)=1) ∨
    ((x)=8 ∧ (y)=18 ∧ (z)=17 ∧ (q)=14 ∧ (eta)=1 ∧ (theta)=1 ∧ (phi)=0) ∨
    ((x)=9 ∧ (y)=9 ∧ (z)=9 ∧ (q)=9 ∧ (eta)=0 ∧ (theta)=1 ∧ (phi)=1)))
    (hLower : 7≤x) (hQ : q=9) :
    (x=8 ∧ y=17 ∧ z=14 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
    (x=9 ∧ y=9 ∧ z=9 ∧ eta=0 ∧ theta=1 ∧ phi=1) := by
  simpa only [BoundaryRows] using (strict_with_seven_lower x y z q eta theta phi hRows hLower hQ)

#print axioms strict_with_seven_lower

example (x y z q eta theta phi : Nat)
    (hRows : (((x)=4 ∧ (y)=9 ∧ (z)=9 ∧ (q)=9 ∧ (eta)=0 ∧ (theta)=1 ∧ (phi)=1) ∨
    ((x)=6 ∧ (y)=14 ∧ (z)=9 ∧ (q)=9 ∧ (eta)=1 ∧ (theta)=1 ∧ (phi)=1) ∨
    ((x)=8 ∧ (y)=17 ∧ (z)=14 ∧ (q)=9 ∧ (eta)=0 ∧ (theta)=0 ∧ (phi)=1) ∨
    ((x)=8 ∧ (y)=17 ∧ (z)=15 ∧ (q)=10 ∧ (eta)=0 ∧ (theta)=1 ∧ (phi)=0) ∨
    ((x)=8 ∧ (y)=17 ∧ (z)=15 ∧ (q)=11 ∧ (eta)=0 ∧ (theta)=1 ∧ (phi)=1) ∨
    ((x)=8 ∧ (y)=18 ∧ (z)=17 ∧ (q)=14 ∧ (eta)=1 ∧ (theta)=1 ∧ (phi)=0) ∨
    ((x)=9 ∧ (y)=9 ∧ (z)=9 ∧ (q)=9 ∧ (eta)=0 ∧ (theta)=1 ∧ (phi)=1)))
    (hExit : q=10 ∨ q=11 ∨ q=14) :
    (x=8 ∧ y=17 ∧ z=15 ∧ q=10 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
    (x=8 ∧ y=17 ∧ z=15 ∧ q=11 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
    (x=8 ∧ y=18 ∧ z=17 ∧ q=14 ∧ eta=1 ∧ theta=1 ∧ phi=0) := by
  simpa only [BoundaryRows] using (selected_boundary_rows x y z q eta theta phi hRows hExit)

#print axioms selected_boundary_rows

example
    (u : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q i=9 ∨ Q i=10 ∨ Q i=11 ∨ Q i=14) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    ((((u i))=4 ∧ ((T i))=9 ∧ ((R i))=9 ∧ ((Q i))=9 ∧ ((carry u (L-(i+1))))=0 ∧ ((carry T (L-(i+1))))=1 ∧ ((carry R (L-(i+1))))=1) ∨
    (((u i))=6 ∧ ((T i))=14 ∧ ((R i))=9 ∧ ((Q i))=9 ∧ ((carry u (L-(i+1))))=1 ∧ ((carry T (L-(i+1))))=1 ∧ ((carry R (L-(i+1))))=1) ∨
    (((u i))=8 ∧ ((T i))=17 ∧ ((R i))=14 ∧ ((Q i))=9 ∧ ((carry u (L-(i+1))))=0 ∧ ((carry T (L-(i+1))))=0 ∧ ((carry R (L-(i+1))))=1) ∨
    (((u i))=8 ∧ ((T i))=17 ∧ ((R i))=15 ∧ ((Q i))=10 ∧ ((carry u (L-(i+1))))=0 ∧ ((carry T (L-(i+1))))=1 ∧ ((carry R (L-(i+1))))=0) ∨
    (((u i))=8 ∧ ((T i))=17 ∧ ((R i))=15 ∧ ((Q i))=11 ∧ ((carry u (L-(i+1))))=0 ∧ ((carry T (L-(i+1))))=1 ∧ ((carry R (L-(i+1))))=1) ∨
    (((u i))=8 ∧ ((T i))=18 ∧ ((R i))=17 ∧ ((Q i))=14 ∧ ((carry u (L-(i+1))))=1 ∧ ((carry T (L-(i+1))))=1 ∧ ((carry R (L-(i+1))))=0) ∨
    (((u i))=9 ∧ ((T i))=9 ∧ ((R i))=9 ∧ ((Q i))=9 ∧ ((carry u (L-(i+1))))=0 ∧ ((carry T (L-(i+1))))=1 ∧ ((carry R (L-(i+1))))=1)) ∧
    carry u (i+1)=(u i+1)/10 ∧
    carry T (i+1)=T i/10 ∧ carry R (i+1)=R i/10 := by
  simpa only [BoundaryRows] using (actual_boundary_rows u L i hu hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover)

#print axioms actual_boundary_rows

example
    (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hPrevious : e (i-1)=8+9*carry e (E-(i-1))) :
    7≤u i := by
  simpa only [BoundaryRows] using (matched_eight_predecessor_lower e u E L i he hEL heg heu hi0 hi hPrevious)

#print axioms matched_eight_predecessor_lower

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
    (hPrevious : e (i-1)=8+9*carry e (E-(i-1)))
    (hNine : nextColumns (nextColumns (nextColumns u L) L) L i=9) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    Q i=9 ∧
    ((u i=8 ∧ T i=17 ∧ R i=14 ∧
      carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=1 ∧
      carry u (i+1)=0 ∧ carry T (i+1)=1 ∧ carry R (i+1)=1) ∨
     (u i=9 ∧ T i=9 ∧ R i=9 ∧
      carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=1 ∧
      carry u (i+1)=1 ∧ carry T (i+1)=0 ∧ carry R (i+1)=0)) := by
  simpa only [BoundaryRows] using (actual_matched_eight_strict e u E L i he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hPrevious hNine)

#print axioms actual_matched_eight_strict
