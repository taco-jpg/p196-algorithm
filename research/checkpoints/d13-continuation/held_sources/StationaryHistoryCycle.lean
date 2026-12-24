prelude
import P196.UniformSixRelaxationProbe.StationaryTripleCycle

/-! A twelve-row witness in the stronger saved fixed-coordinate relaxation.
The established StationaryTripleCycle arithmetic and earlier filters are
imported unchanged. This module adds explicit small-jump, outer four-six,
and no-nine-seed predicates on all three retained columns.
These are predicates of an abstract relation: the finite certificate does
not assert a First228 stream, a cap, or a physical realization. The fourth
coefficient and its inlet remain edge-local. Mathematical acceptance of
any physical filter is recorded separately from this literal certificate. -/
namespace UniformSixRelaxationProbe.StationaryHistoryCycle
open StationaryTripleCycle

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

abbrev Position := Fin 12
def advance (p : Position) : Position :=
  ⟨(p.val+1)%12,Nat.mod_lt _ (by decide)⟩
def phaseOf (p : Position) : Phase :=
  ⟨p.val%6,Nat.mod_lt _ (by decide)⟩

def SmallJump (a b c d rightMiddle : Nat) : Prop :=
  a≤3 → b=a+10 → c=2*a+1 → rightMiddle≤8 → d=2*a+1
instance (a b c d rightMiddle : Nat) :
    Decidable (SmallJump a b c d rightMiddle) := by
  unfold SmallJump
  infer_instance

def OuterTurn (a b c d e : Nat) : Prop :=
  a=4 → b=6 → c=14 → d=10 → e≤1
instance (a b c d e : Nat) : Decidable (OuterTurn a b c d e) := by
  unfold OuterTurn
  infer_instance

def EvenFilters (p : Phase) (a b c d e : Row) : Prop :=
  p.val%2=0 →
    SmallJump a.w b.w c.w d.w b.z ∧
    SmallJump a.z b.z c.z d.z b.x ∧
    SmallJump a.x b.x c.x d.x (uniform (p.val+1)) ∧
    OuterTurn a.w b.w c.w d.w e.w ∧
    OuterTurn a.z b.z c.z d.z e.z ∧
    OuterTurn a.x b.x c.x d.x e.x
instance (p : Phase) (a b c d e : Row) :
    Decidable (EvenFilters p a b c d e) := by
  unfold EvenFilters
  infer_instance

def PairClear (a b lowNow lowNext highNow highNext : Nat) : Prop :=
  ¬ (a=9 ∧ b=9 ∧ lowNow=1 ∧ lowNext=1 ∧ highNow=0 ∧ highNext=1)
instance (a b lowNow lowNext highNow highNext : Nat) :
    Decidable (PairClear a b lowNow lowNext highNow highNext) := by
  unfold PairClear
  infer_instance

def NoNineSeed (p : Phase) (a b : Row) : Prop :=
  p.val%2=0 →
    PairClear a.w b.w (lowWCarry a) (lowWCarry b)
      (highWCarry p a) (highWCarry (next p) b) ∧
    PairClear a.z b.z (lowZCarry a) (lowZCarry b)
      (highZCarry p a) (highZCarry (next p) b) ∧
    PairClear a.x b.x (lowXCarry a) (lowXCarry b)
      (highXCarry p a) (highXCarry (next p) b)
instance (p : Phase) (a b : Row) : Decidable (NoNineSeed p a b) := by
  unfold NoNineSeed
  infer_instance

def StrongCertificate (p : Phase) (a b c d e : Row) : Prop :=
  StationaryTripleCycle.Certificate p a b c d e ∧
    EvenFilters p a b c d e ∧ NoNineSeed p a b
instance (p : Phase) (a b c d e : Row) :
    Decidable (StrongCertificate p a b c d e) := by
  unfold StrongCertificate
  infer_instance

def cycle (p : Position) : Row :=
  [⟨0,2,11,2,0⟩,⟨2,2,4,10,0⟩,⟨5,4,8,2,0⟩,⟨7,9,12,0,0⟩,
   ⟨15,9,5,0,0⟩,⟨6,5,15,10,0⟩,⟨13,11,11,5,0⟩,⟨9,6,4,10,0⟩,
   ⟨9,13,8,14,0⟩,⟨5,4,12,0,0⟩,⟨10,9,5,18,0⟩,⟨10,0,15,9,0⟩].getD
    p.val ⟨0,0,0,0,0⟩

/-- Every literal edge and all five-row windows, including both wraps. -/
theorem cycle_certificate (p : Position) :
    StrongCertificate (phaseOf p) (cycle p) (cycle (advance p))
      (cycle (advance (advance p))) (cycle (advance (advance (advance p))))
      (cycle (advance (advance (advance (advance p))))) := by
  have checks : ∀ q : Position,
      StrongCertificate (phaseOf q) (cycle q) (cycle (advance q))
        (cycle (advance (advance q))) (cycle (advance (advance (advance q))))
        (cycle (advance (advance (advance (advance q))))) := by
    decide +kernel
  exact checks p

theorem cycle_nonreference : (cycle ⟨0,by decide⟩).x≠uniform 0 := by
  decide +kernel

theorem stronger_filtered_cycle : ∃ W : Position → Row,
    (∀ p, StrongCertificate (phaseOf p) (W p) (W (advance p))
      (W (advance (advance p))) (W (advance (advance (advance p))))
      (W (advance (advance (advance (advance p)))))) ∧
    ∃ p, (W p).x≠uniform (phaseOf p).val :=
  ⟨cycle,cycle_certificate,⟨⟨0,by decide⟩,cycle_nonreference⟩⟩

def position (t : Nat) : Position := ⟨t%12,Nat.mod_lt _ (by decide)⟩
def walk (t : Nat) : Row := cycle (position t)

private theorem position_succ (t : Nat) :
    position (t+1)=advance (position t) := by
  apply Fin.eq_of_val_eq
  change (t+1)%12=(t%12+1)%12
  simp only [Nat.add_mod,Nat.mod_mod]

private theorem phase_position (t : Nat) :
    phaseOf (position t)=StationaryTripleCycle.phase t := by
  apply Fin.eq_of_val_eq
  change (t%12)%6=t%6
  have h := congrArg (fun n : Nat => n%6) (Nat.mod_add_div t 12)
  have h12 : 12%6=0 := by decide
  simpa only [Nat.add_mod,Nat.mul_mod,h12,Nat.zero_mul,Nat.zero_mod,
    Nat.add_zero,Nat.mod_mod] using h

theorem infinite_certificates (t : Nat) :
    StrongCertificate (StationaryTripleCycle.phase t)
      (walk t) (walk (t+1)) (walk (t+1+1))
      (walk (t+1+1+1)) (walk (t+1+1+1+1)) := by
  simpa only [walk,position_succ,phase_position] using
    cycle_certificate (position t)

theorem recurrent_nonreference (k : Nat) :
    (walk (12*k)).x≠uniform (12*k) := by
  have hm : (12*k)%12=0 := by
    simp only [Nat.mul_mod,Nat.mod_self,Nat.zero_mul,Nat.zero_mod]
  have hp : position (12*k)=⟨0,by decide⟩ := by
    apply Fin.eq_of_val_eq
    exact hm
  have h12 : 12%6=0 := by decide
  have hu : uniform (12*k)=uniform 0 := by
    simp only [uniform,Nat.mul_mod,h12,Nat.zero_mul,Nat.zero_mod]
  simpa only [walk,hp,hu] using cycle_nonreference

#print axioms cycle_certificate
#print axioms cycle_nonreference
#print axioms stronger_filtered_cycle
#print axioms infinite_certificates
#print axioms recurrent_nonreference
end UniformSixRelaxationProbe.StationaryHistoryCycle
