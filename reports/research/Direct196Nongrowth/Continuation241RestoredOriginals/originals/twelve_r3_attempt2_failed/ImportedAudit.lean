import P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveImmediateSelected

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveImmediateSelected
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (u : Nat → Nat) (L q : Nat) (hu : Admissible L u) (hq : q<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u q=1) (hUB : carry u (L-q)=0)
    (hTL : carry (nextColumns u L) q=0)
    (hTB : carry (nextColumns u L) (L-q)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) q=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-q)=1)
    (hCover : nextColumns (nextColumns (nextColumns u L) L) L q=9 ∨
      nextColumns (nextColumns (nextColumns u L) L) L q=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L q=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L q=14) :
    (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (((u q)=1 ∧ (T q)=4 ∧ (R q)=9 ∧ (Q q)=9 ∧ (carry u (L-(q+1)))=1 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=1) ∨
  ((u q)=3 ∧ (T q)=7 ∧ (R q)=14 ∧ (Q q)=9 ∧ (carry u (L-(q+1)))=0 ∧ (carry T (L-(q+1)))=0 ∧ (carry R (L-(q+1)))=1) ∨
  ((u q)=3 ∧ (T q)=7 ∧ (R q)=15 ∧ (Q q)=10 ∧ (carry u (L-(q+1)))=0 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=0) ∨
  ((u q)=3 ∧ (T q)=7 ∧ (R q)=15 ∧ (Q q)=11 ∧ (carry u (L-(q+1)))=0 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=1) ∨
  ((u q)=3 ∧ (T q)=8 ∧ (R q)=17 ∧ (Q q)=14 ∧ (carry u (L-(q+1)))=1 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=0)) ∧
  carry u (q+1)=0 ∧ carry T (q+1)=0 ∧ carry R (q+1)=R q/10) := by
  exact physical_after_twelve_covered_point u L q hu hq hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hCover

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveImmediateSelected.physical_after_twelve_covered_point

example
    (e u : Nat → Nat) (E L p selected : Nat)
    (he : Admissible E e) (hu : Admissible L u) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ r, r<L → nextColumns e E r=u r)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : p+2<E)
    (hEAliases : (e p=4 ∧ carry e (E-p)=0) ∨
      (e p=13 ∧ carry e (E-p)=1))
    (hUL : carry u (p+1)=1) (hUB : carry u (L-(p+1))=0)
    (hTL : carry (nextColumns u L) (p+1)=0)
    (hTB : carry (nextColumns u L) (L-(p+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (p+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(p+1))=1)
    (hBefore : p<selected)
    (hNine : ∀ r, p<r → r<selected →
      nextColumns (nextColumns (nextColumns u L) L) L r=9)
    (hExit : nextColumns (nextColumns (nextColumns u L) L) L selected=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=14) :
    let q := p+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    selected=q ∧ e p=13 ∧ carry e (E-p)=1 ∧ carry e q=1 ∧
    u q=3 ∧ e q=9 ∧ carry e (E-q)=0 ∧ carry e (q+1)=1 ∧
    output e q=0 ∧ carry e (E-(q+1))=0 ∧ (let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  (((u q)=1 ∧ (T q)=4 ∧ (R q)=9 ∧ (Q q)=9 ∧ (carry u (L-(q+1)))=1 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=1) ∨
  ((u q)=3 ∧ (T q)=7 ∧ (R q)=14 ∧ (Q q)=9 ∧ (carry u (L-(q+1)))=0 ∧ (carry T (L-(q+1)))=0 ∧ (carry R (L-(q+1)))=1) ∨
  ((u q)=3 ∧ (T q)=7 ∧ (R q)=15 ∧ (Q q)=10 ∧ (carry u (L-(q+1)))=0 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=0) ∨
  ((u q)=3 ∧ (T q)=7 ∧ (R q)=15 ∧ (Q q)=11 ∧ (carry u (L-(q+1)))=0 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=1) ∨
  ((u q)=3 ∧ (T q)=8 ∧ (R q)=17 ∧ (Q q)=14 ∧ (carry u (L-(q+1)))=1 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=0)) ∧
  carry u (q+1)=0 ∧ carry T (q+1)=0 ∧ carry R (q+1)=R q/10) ∧
    (((T q)=7 ∧ (R q)=15 ∧ (Q q)=10 ∧ (carry u (L-(q+1)))=0 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=0) ∨
  ((T q)=7 ∧ (R q)=15 ∧ (Q q)=11 ∧ (carry u (L-(q+1)))=0 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=1) ∨
  ((T q)=8 ∧ (R q)=17 ∧ (Q q)=14 ∧ (carry u (L-(q+1)))=1 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=0)) := by
  exact physical_twelve_alias_selected_exit e u E L p selected he hu hEL heg heu hU0 hT0 hR0 hRoom hEAliases hUL hUB hTL hTB hRL hRB hBefore hNine hExit

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveImmediateSelected.physical_twelve_alias_selected_exit

