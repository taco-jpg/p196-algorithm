import P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedThirteenNext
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
    (hThirteen : u p=13)
    (hUL : carry u (p+1)=1) (hUB : carry u (L-(p+1))=0)
    (hTL : carry (nextColumns u L) (p+1)=0)
    (hTB : carry (nextColumns u L) (L-(p+1))=1)
    (hRL : carry (nextColumns (nextColumns u L) L) (p+1)=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(p+1))=1)
    (hBefore : p<selected)
    (hExit : nextColumns (nextColumns (nextColumns u L) L) L selected=10 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=11 ∨
      nextColumns (nextColumns (nextColumns u L) L) L selected=14)
    (hRun : ∀ j, p<j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9) :
    (
      let q := p+1
      let r := q+1
      let Q := nextColumns (nextColumns (nextColumns u L) L) L
      e p=5+9*carry e (E-p) ∧ carry e q=carry e (E-p) ∧
      ((e p=5 ∧ carry e (E-p)=0 ∧ carry e q=0) ∨
       (e p=14 ∧ carry e (E-p)=1 ∧ carry e q=1)) ∧
      q≤selected ∧
      ((q=selected ∧ (Q q=10 ∨ Q q=11 ∨ Q q=14)) ∨
       (q<selected ∧ r<selected ∧ r+1<E ∧ selected-r<selected-p ∧
        (let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      u q=8 ∧ T q=17 ∧ R q=14 ∧ Q q=9 ∧
      carry u (L-(q+1))=0 ∧ carry T (L-(q+1))=0 ∧ carry R (L-(q+1))=0 ∧
      carry u (q+1)=0 ∧ carry T (q+1)=1 ∧ carry R (q+1)=1) ∧
        e q=3+9*carry e (E-q) ∧ carry e r=carry e (E-q) ∧
        ((e q=3 ∧ carry e (E-q)=0 ∧ carry e r=0) ∨
         (e q=12 ∧ carry e (E-q)=1 ∧ carry e r=1)) ∧
        (let T := nextColumns u L
      let R := nextColumns T L
      let Q := nextColumns R L
      u r=4 ∧ T r=9 ∧ R r=9 ∧ Q r=9 ∧
      carry u (L-(r+1))=1 ∧ carry T (L-(r+1))=0 ∧ carry R (L-(r+1))=0 ∧
      carry u (r+1)=0 ∧ carry T (r+1)=1 ∧ carry R (r+1)=1 ∧
      e r=1+9*carry e (E-r) ∧ carry e (r+1)=carry e (E-r) ∧
      ((e r=1 ∧ carry e (E-r)=0 ∧ carry e (r+1)=0) ∨
       (e r=10 ∧ carry e (E-r)=1 ∧ carry e (r+1)=1)))))
    ) ∧
    (
      p+1<selected →
        let q := p+1
        let r := q+1
        let s := r+1
        let Q := nextColumns (nextColumns (nextColumns u L) L) L
        r<selected ∧ s<E ∧ s≤selected ∧ selected-s<selected-p ∧
        9≤u s ∧ u s≤11 ∧ (
          let T := nextColumns u L
          let R := nextColumns T L
          let Q := nextColumns R L
          (u s=9 ∧ T s=9 ∧ R s=9 ∧ Q s=9 ∧ carry u (L-(s+1))=1 ∧ carry T (L-(s+1))=0 ∧ carry R (L-(s+1))=0 ∧ carry u (s+1)=0 ∧ carry T (s+1)=1 ∧ carry R (s+1)=1) ∨
          (u s=10 ∧ T s=1 ∧ R s=4 ∧ Q s=9 ∧ carry u (L-(s+1))=1 ∧ carry T (L-(s+1))=1 ∧ carry R (L-(s+1))=0 ∧ carry u (s+1)=1 ∧ carry T (s+1)=0 ∧ carry R (s+1)=0) ∨
          (u s=10 ∧ T s=1 ∧ R s=4 ∧ Q s=10 ∧ carry u (L-(s+1))=1 ∧ carry T (L-(s+1))=1 ∧ carry R (L-(s+1))=1 ∧ carry u (s+1)=1 ∧ carry T (s+1)=0 ∧ carry R (s+1)=0) ∨
          (u s=11 ∧ T s=2 ∧ R s=5 ∧ Q s=11 ∧ carry u (L-(s+1))=0 ∧ carry T (L-(s+1))=0 ∧ carry R (L-(s+1))=0 ∧ carry u (s+1)=1 ∧ carry T (s+1)=0 ∧ carry R (s+1)=0) ∨
          (u s=11 ∧ T s=2 ∧ R s=6 ∧ Q s=14 ∧ carry u (L-(s+1))=0 ∧ carry T (L-(s+1))=1 ∧ carry R (L-(s+1))=1 ∧ carry u (s+1)=1 ∧ carry T (s+1)=0 ∧ carry R (s+1)=0)
        ) ∧
        ((s<selected ∧ Q s=9 ∧ (u s=9 ∨ u s=10)) ∨
         (s=selected ∧ ((u s=10 ∧ Q s=10) ∨
           (u s=11 ∧ (Q s=11 ∨ Q s=14)))))
    ) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedThirteenNext.physical_paired_thirteen_next
    e u E L p selected he hu hEL heg heu hU0 hT0 hR0 hp0 hRoom hOne hPrevious hLow hThirteen hUL hUB hTL hTB hRL hRB hBefore hExit hRun

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedThirteenNext.physical_paired_thirteen_next
