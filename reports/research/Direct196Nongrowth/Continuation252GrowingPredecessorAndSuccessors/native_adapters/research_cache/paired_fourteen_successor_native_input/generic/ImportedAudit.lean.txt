import P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFourteenSuccessor
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (e u : Nat → Nat) (E L p selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hp0 : 0<p) (hRoom : p+2<E) (hOne : u 1=7)
    (hPrevious : e (p-1)=8+9*carry e (E-(p-1)))
    (hLow : carry e p=carry e (E-(p-1)))
    (hFourteen : u p=14)
    (hUL : carry u (p+1)=1) (hUB : carry u (L-(p+1))=1)
    (hTL : carry (nextColumns u L) (p+1)=1)
    (hTB : carry (nextColumns u L) (L-(p+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (p+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(p+1))=1)
    (hBefore : p<selected)
    (hExit : nextColumns (nextColumns (nextColumns u L) L) L selected=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=14)
    (hRun : ∀ j, p<j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    let q := p+1
    let r := q+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (let q := p+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    e p=6+9*carry e (E-p) ∧ carry e q=carry e (E-p) ∧
    ((e p=6 ∧ carry e (E-p)=0 ∧ carry e q=0) ∨
      (e p=15 ∧ carry e (E-p)=1 ∧ carry e q=1)) ∧
    (((u q)=11 ∧ (T q)=4 ∧ (R q)=9 ∧ (Q q)=9 ∧ (carry u (L-(q+1)))=1 ∧ (carry T (L-(q+1)))=0 ∧ (carry R (L-(q+1)))=1 ∧ (carry u (q+1))=1 ∧ (carry T (q+1))=0 ∧ (carry R (q+1))=0) ∨
    ((u q)=12 ∧ (T q)=6 ∧ (R q)=14 ∧ (Q q)=9 ∧ (carry u (L-(q+1)))=1 ∧ (carry T (L-(q+1)))=1 ∧ (carry R (L-(q+1)))=1 ∧ (carry u (q+1))=1 ∧ (carry T (q+1))=0 ∧ (carry R (q+1))=1) ∨
    ((u q)=13 ∧ (T q)=7 ∧ (R q)=15 ∧ (Q q)=10 ∧ (carry u (L-(q+1)))=0 ∧ (carry T (L-(q+1)))=0 ∧ (carry R (L-(q+1)))=0 ∧ (carry u (q+1))=1 ∧ (carry T (q+1))=0 ∧ (carry R (q+1))=1) ∨
    ((u q)=13 ∧ (T q)=7 ∧ (R q)=15 ∧ (Q q)=11 ∧ (carry u (L-(q+1)))=0 ∧ (carry T (L-(q+1)))=0 ∧ (carry R (L-(q+1)))=1 ∧ (carry u (q+1))=1 ∧ (carry T (q+1))=0 ∧ (carry R (q+1))=1) ∨
    ((u q)=13 ∧ (T q)=8 ∧ (R q)=17 ∧ (Q q)=14 ∧ (carry u (L-(q+1)))=1 ∧ (carry T (L-(q+1)))=0 ∧ (carry R (L-(q+1)))=0 ∧ (carry u (q+1))=1 ∧ (carry T (q+1))=0 ∧ (carry R (q+1))=1) ∨
    ((u q)=14 ∧ (T q)=9 ∧ (R q)=9 ∧ (Q q)=9 ∧ (carry u (L-(q+1)))=0 ∧ (carry T (L-(q+1)))=0 ∧ (carry R (L-(q+1)))=1 ∧ (carry u (q+1))=1 ∧ (carry T (q+1))=1 ∧ (carry R (q+1))=0)) ∧
    ((u q=11 ∧ e q=5+9*carry e (E-q) ∧ carry e (q+1)=carry e (E-q) ∧
      ((e q=5 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0) ∨
        (e q=14 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1))) ∨
    (u q=12 ∧ e q=6+9*carry e (E-q) ∧ carry e (q+1)=carry e (E-q) ∧
      ((e q=6 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0) ∨
        (e q=15 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1))) ∨
    (u q=13 ∧ e q=7+9*carry e (E-q) ∧ carry e (q+1)=carry e (E-q) ∧
      ((e q=7 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0) ∨
        (e q=16 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1))) ∨
    (u q=14 ∧ e q=8+9*carry e (E-q) ∧ carry e (q+1)=carry e (E-q) ∧
      ((e q=8 ∧ carry e (E-q)=0 ∧ carry e (q+1)=0) ∨
        (e q=17 ∧ carry e (E-q)=1 ∧ carry e (q+1)=1))))) ∧ q≤selected ∧ u q≠12 ∧
    ((q<selected ∧ u q=11 ∧ T q=4 ∧ R q=9 ∧ Q q=9) ∨
     (q=selected ∧ u q=13 ∧ T q=7 ∧ R q=15 ∧ Q q=10) ∨
     (q=selected ∧ u q=13 ∧ T q=7 ∧ R q=15 ∧ Q q=11) ∨
     (q=selected ∧ u q=13 ∧ T q=8 ∧ R q=17 ∧ Q q=14) ∨
     (q<selected ∧ u q=14 ∧ T q=9 ∧ R q=9 ∧ Q q=9)) ∧
    (u q=14 →
      r<selected ∧ r+1<E ∧ selected-r<selected-p ∧
      ((
      let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      u r=9 ∧ T r=9 ∧ R r=9 ∧ Q r=9 ∧
      carry u (L-(r+1))=0 ∧ carry T (L-(r+1))=0 ∧ carry R (L-(r+1))=1 ∧
      carry u (r+1)=1 ∧ carry T (r+1)=1 ∧ carry R (r+1)=0) ∧
    e r=1+9*carry e (E-r) ∧ carry e (r+1)=carry e (E-r) ∧
    ((e r=1 ∧ carry e (E-r)=0 ∧ carry e (r+1)=0) ∨
     (e r=10 ∧ carry e (E-r)=1 ∧ carry e (r+1)=1))))
:= by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFourteenSuccessor.physical_paired_fourteen_successor
    e u E L p selected he hu hEL heg heu hU0 hT0 hR0 hp0 hRoom hOne hPrevious hLow hFourteen hUL hUB hTL hTB hRL hRB hBefore hExit hRun

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFourteenSuccessor.physical_paired_fourteen_successor
