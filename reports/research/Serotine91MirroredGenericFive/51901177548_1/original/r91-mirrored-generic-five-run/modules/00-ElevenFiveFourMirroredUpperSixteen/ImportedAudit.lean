import P196.Direct196Nongrowth.ElevenFiveFourMirroredUpperSixteen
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
    (hULow : carry u i=1) (hUBack : carry u (L-i)=1)
    (hTLow : carry (nextColumns u L) i=0)
    (hTBack : carry (nextColumns u L) (L-i)=1)
    (hRLow : carry (nextColumns (nextColumns u L) L) i=1)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hUpper : u i≤16) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    R i=9 ∧ Q i=0 ∧
    carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=1 ∧
    carry u (i+1)=1 ∧ carry R (i+1)=1 ∧
    ((u i=14 ∧ T i=9 ∧ carry u (L-(i+1))=0 ∧ carry T (i+1)=0) ∨
     (u i=16 ∧ T i=14 ∧ carry u (L-(i+1))=1 ∧ carry T (i+1)=1)) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredUpperSixteen.physical_all_back_one_upper_sixteen u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack hUpper

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredUpperSixteen.physical_all_back_one_upper_sixteen
