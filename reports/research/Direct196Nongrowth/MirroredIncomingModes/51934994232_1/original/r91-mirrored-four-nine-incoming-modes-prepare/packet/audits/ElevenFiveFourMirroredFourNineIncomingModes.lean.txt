import P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineIncomingModes
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

example
    (a e : Nat → Nat) (A E y : Nat)
    (ha : Admissible A a) (hEA : E=A+1) (hag : carry a A=1)
    (hae : ∀ j, j<E → nextColumns a A j=e j)
    (hRoom : y+3<A)
    (hEB : e (y+1)=3 ∨ e (y+1)=12)
    (hEC : e ((y+1)+1)=1 ∨ e ((y+1)+1)=10)
    (hEV : e (((y+1)+1)+1)=8 ∨ e (((y+1)+1)+1)=17) :
    let b := y+1
    let c := b+1
    let v := c+1
    let alpha := carry a (A-y)
    let beta := carry a (A-b)
    let gamma := carry a (A-c)
    let delta := carry a (A-v)
    let kappa := carry a (A-(v+1))
    alpha≤1 ∧ beta≤1 ∧ gamma≤1 ∧ delta≤1 ∧ kappa≤1 ∧
    carry a b≤1 ∧ carry a c≤1 ∧ carry a v≤1 ∧ carry a (v+1)≤1 ∧
    a b+carry a b+a y+beta=e b+10*alpha+10*carry a c ∧
    a c+carry a c+a b+gamma=e c+10*beta+10*carry a v ∧
    a v+carry a v+a c+delta=e v+10*gamma+10*carry a (v+1) ∧
    (a y=9 ∧ alpha=0 ∧ beta=0 ∧ carry a b=1 →
      e b=12 ∧ a b=2 ∧ beta=0 ∧ carry a c=0 ∧
      e c=10 ∧ a c=8+9*gamma ∧ carry a v=gamma ∧
      ((e v=8 ∧ a v=0 ∧ delta=0 ∧ carry a (v+1)=0) ∨
       (e v=8 ∧ a v=9 ∧ delta=1 ∧ carry a (v+1)=1 ∧ gamma=1 ∧ kappa=1) ∨
       (e v=17 ∧ a v=9 ∧ delta=0 ∧ carry a (v+1)=0 ∧ gamma=0 ∧ kappa=0) ∨
       (e v=17 ∧ a v=18 ∧ delta=1 ∧ carry a (v+1)=1))) ∧
    (a y=8+9*alpha ∧ carry a b=alpha →
      e b=12 ∧ a b=4+9*beta ∧ carry a c=beta ∧
      e c=10 ∧ a c=6+9*gamma ∧ carry a v=gamma ∧
      e v=8 ∧ a v=2+9*delta ∧ carry a (v+1)=delta) ∧
    (a y=3+9*alpha ∧ carry a b=alpha →
      ((e b=3 ∧ a b=0 ∧ beta=0 ∧ carry a c=0) ∨
       (e b=3 ∧ a b=9 ∧ beta=1 ∧ carry a c=1 ∧ alpha=1 ∧ gamma=1) ∨
       (e b=12 ∧ a b=9 ∧ beta=0 ∧ carry a c=0 ∧ alpha=0 ∧ gamma=0) ∨
       (e b=12 ∧ a b=18 ∧ beta=1 ∧ carry a c=1)) ∧
      ((a c=1+9*gamma ∧ carry a v=gamma) ∨
       (e b=3 ∧ a b=0 ∧ beta=0 ∧ carry a c=0 ∧
        e c=10 ∧ a c=9 ∧ gamma=1 ∧ delta=1 ∧ carry a v=0)) ∧
      ((a c=1+9*gamma ∧ carry a v=gamma ∧
        e v=8 ∧ a v=7+9*delta ∧ carry a (v+1)=delta) ∨
       (e b=3 ∧ a b=0 ∧ beta=0 ∧ carry a c=0 ∧
        e c=10 ∧ a c=9 ∧ gamma=1 ∧ delta=1 ∧ carry a v=0 ∧
        e v=8 ∧ a v=18 ∧ carry a (v+1)=1))) := by
  exact P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineIncomingModes.physical_mirrored_four_nine_incoming_modes a e A E y ha hEA hag hae hRoom hEB hEC hEV

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineIncomingModes.physical_mirrored_four_nine_incoming_modes
