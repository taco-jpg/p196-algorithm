import P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hULow : carry u i=0) (hUBack : carry u (L-i)=1)
    (hTLow : carry (nextColumns u L) i=1)
    (hTBack : carry (nextColumns u L) (L-i)=0)
    (hRLow : carry (nextColumns (nextColumns u L) L) i=0)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hUpper : u i≤11) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
    carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=1 ∧
    carry u (i+1)=0 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0 := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet.actual_reflected_one_upper_eleven u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack hUpper

example
    (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hiE : i<E)
    (hEPrevious : e (i-1)=1+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hULow : carry u i=0) (hUBack : carry u (L-i)=1)
    (hTLow : carry (nextColumns u L) i=1)
    (hTBack : carry (nextColumns u L) (L-i)=0)
    (hRLow : carry (nextColumns (nextColumns u L) L) i=0)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i)=1) :
    (    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
    carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=1 ∧
    carry u (i+1)=0 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0) ∧
    carry e (E-(i-1))≤1 ∧ carry e (E-i)≤1 ∧
    carry e (E-(i+1))≤1 ∧ carry e (i+1)≤1 ∧
    u i+carry e (E-(i-1))=output e i+1+carry e (E-i) ∧
    e i+carry e (E-i)=8+10*carry e (i+1) ∧
    e i=8+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) ∧
    ((e i=8 ∧ carry e (E-i)=0 ∧ carry e (i+1)=0) ∨
      (e i=17 ∧ carry e (E-i)=1 ∧ carry e (i+1)=1)) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet.physical_one_ten_incoming_nine e u E L i he hu hLE heg heu hi0 hiE hEPrevious hELow hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet.actual_reflected_one_upper_eleven
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet.physical_one_ten_incoming_nine
