import P196.Direct196Nongrowth.OneLowTwoBackFourteenPhysicalCore
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
open P196.Direct196Nongrowth.ElevenFiveFourMirroredOneLowTerminalRows
open P196.Direct196Nongrowth.OneLowTwoBackFourteenPhysicalCore
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (e u : Nat → Nat) (E L p : Nat)
    (he : Admissible E e) (hu : Admissible L u) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ b, b<L → nextColumns e E b=u b)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : p+2<E)
    (hEP : e p=6+9*carry e (E-p))
    (hELQ : carry e (p+1)=carry e (E-p))
    (hUL : carry u (p+1)=1) (hUB : carry u (L-(p+1))=1)
    (hTL : carry (nextColumns u L) (p+1)=1)
    (hTB : carry (nextColumns u L) (L-(p+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (p+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(p+1))=1)
    (hQCover : nextColumns (nextColumns (nextColumns (u) (L)) (L)) (L) (p+1)=9 ∨
      nextColumns (nextColumns (nextColumns (u) (L)) (L)) (L) (p+1)=10 ∨ nextColumns (nextColumns (nextColumns (u) (L)) (L)) (L) (p+1)=11 ∨
      nextColumns (nextColumns (nextColumns (u) (L)) (L)) (L) (p+1)=14) :
    (
let q := (p)+1
  let T := nextColumns (u) (L)
  let R := nextColumns T (L)
  let Q := nextColumns R (L)
  (e) (p)=6+9*carry (e) ((E)-(p)) ∧ carry (e) q=carry (e) ((E)-(p)) ∧
  (((e) (p)=6 ∧ carry (e) ((E)-(p))=0 ∧ carry (e) q=0) ∨
    ((e) (p)=15 ∧ carry (e) ((E)-(p))=1 ∧ carry (e) q=1)) ∧
  (
(((u) q)=11 ∧ (T q)=4 ∧ (R q)=9 ∧ (Q q)=9 ∧ (carry (u) ((L)-(q+1)))=1 ∧ (carry T ((L)-(q+1)))=0 ∧ (carry R ((L)-(q+1)))=1 ∧ (carry (u) (q+1))=1 ∧ (carry T (q+1))=0 ∧ (carry R (q+1))=0) ∨
  (((u) q)=12 ∧ (T q)=6 ∧ (R q)=14 ∧ (Q q)=9 ∧ (carry (u) ((L)-(q+1)))=1 ∧ (carry T ((L)-(q+1)))=1 ∧ (carry R ((L)-(q+1)))=1 ∧ (carry (u) (q+1))=1 ∧ (carry T (q+1))=0 ∧ (carry R (q+1))=1) ∨
  (((u) q)=13 ∧ (T q)=7 ∧ (R q)=15 ∧ (Q q)=10 ∧ (carry (u) ((L)-(q+1)))=0 ∧ (carry T ((L)-(q+1)))=0 ∧ (carry R ((L)-(q+1)))=0 ∧ (carry (u) (q+1))=1 ∧ (carry T (q+1))=0 ∧ (carry R (q+1))=1) ∨
  (((u) q)=13 ∧ (T q)=7 ∧ (R q)=15 ∧ (Q q)=11 ∧ (carry (u) ((L)-(q+1)))=0 ∧ (carry T ((L)-(q+1)))=0 ∧ (carry R ((L)-(q+1)))=1 ∧ (carry (u) (q+1))=1 ∧ (carry T (q+1))=0 ∧ (carry R (q+1))=1) ∨
  (((u) q)=13 ∧ (T q)=8 ∧ (R q)=17 ∧ (Q q)=14 ∧ (carry (u) ((L)-(q+1)))=1 ∧ (carry T ((L)-(q+1)))=0 ∧ (carry R ((L)-(q+1)))=0 ∧ (carry (u) (q+1))=1 ∧ (carry T (q+1))=0 ∧ (carry R (q+1))=1) ∨
  (((u) q)=14 ∧ (T q)=9 ∧ (R q)=9 ∧ (Q q)=9 ∧ (carry (u) ((L)-(q+1)))=0 ∧ (carry T ((L)-(q+1)))=0 ∧ (carry R ((L)-(q+1)))=1 ∧ (carry (u) (q+1))=1 ∧ (carry T (q+1))=1 ∧ (carry R (q+1))=0)
) ∧
  (
(((u)) (q)=11 ∧ ((e)) (q)=5+9*carry ((e)) (((E))-(q)) ∧ carry ((e)) ((q)+1)=carry ((e)) (((E))-(q)) ∧
    ((((e)) (q)=5 ∧ carry ((e)) (((E))-(q))=0 ∧ carry ((e)) ((q)+1)=0) ∨
      (((e)) (q)=14 ∧ carry ((e)) (((E))-(q))=1 ∧ carry ((e)) ((q)+1)=1))) ∨
  (((u)) (q)=12 ∧ ((e)) (q)=6+9*carry ((e)) (((E))-(q)) ∧ carry ((e)) ((q)+1)=carry ((e)) (((E))-(q)) ∧
    ((((e)) (q)=6 ∧ carry ((e)) (((E))-(q))=0 ∧ carry ((e)) ((q)+1)=0) ∨
      (((e)) (q)=15 ∧ carry ((e)) (((E))-(q))=1 ∧ carry ((e)) ((q)+1)=1))) ∨
  (((u)) (q)=13 ∧ ((e)) (q)=7+9*carry ((e)) (((E))-(q)) ∧ carry ((e)) ((q)+1)=carry ((e)) (((E))-(q)) ∧
    ((((e)) (q)=7 ∧ carry ((e)) (((E))-(q))=0 ∧ carry ((e)) ((q)+1)=0) ∨
      (((e)) (q)=16 ∧ carry ((e)) (((E))-(q))=1 ∧ carry ((e)) ((q)+1)=1))) ∨
  (((u)) (q)=14 ∧ ((e)) (q)=8+9*carry ((e)) (((E))-(q)) ∧ carry ((e)) ((q)+1)=carry ((e)) (((E))-(q)) ∧
    ((((e)) (q)=8 ∧ carry ((e)) (((E))-(q))=0 ∧ carry ((e)) ((q)+1)=0) ∨
      (((e)) (q)=17 ∧ carry ((e)) (((E))-(q))=1 ∧ carry ((e)) ((q)+1)=1)))
)
) := by
  exact P196.Direct196Nongrowth.OneLowTwoBackFourteenPhysicalCore.physical_mirrored_fourteen_e_only_rows e u E L p he hu hEL heg heu hU0 hT0 hR0 hRoom hEP hELQ hUL hUB hTL hTB hRL hRB hQCover

#print axioms P196.Direct196Nongrowth.OneLowTwoBackFourteenPhysicalCore.physical_mirrored_fourteen_e_only_rows
