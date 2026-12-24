import P196.NeutralNineCap.TransparentBlock
namespace NeutralNineCap.TransparentCycle
open NeutralNineCap.TransparentFour NeutralNineCap.TransparentBlock
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def entryClock (t : Nat) : Nat := 1-t%2
def exitClock (t : Nat) : Nat := if t%4=0 ∨ t%4=3 then 1 else 0
def Cycle (m : Nat) (Q : Nat → List Nat) : Prop :=
  ∀ t, t<4*m → TransparentStep (entryClock t) (entryClock t) (exitClock t)
    (Q t) (Q ((t+1)%(4*m)))
def blockMass (m : Nat) (Q : Nat → List Nat) (i : Nat) : Nat :=
  (Q ((4*i)%(4*m))).sum

/-- Four consecutive physical edges give one affine step, including the
actual final edge back to Q0 when i=m-1. No shorter word period is used. -/
theorem cycle_block_mass (m : Nat) (Q : Nat → List Nat)
    (h : Cycle m Q) (i : Nat) (hi : i<m) :
    blockMass m Q (i+1)%9=(7*blockMass m Q i+2)%9 := by
  have h0 := h (4*i) (by omega)
  have h1 := h (4*i+1) (by omega)
  have h2 := h (4*i+2) (by omega)
  have h3 := h (4*i+3) (by omega)
  have e0 : entryClock (4*i)=1 := by simp [entryClock,Nat.mul_mod]
  have e1 : entryClock (4*i+1)=0 := by simp [entryClock,Nat.add_mod,Nat.mul_mod]
  have e2 : entryClock (4*i+2)=1 := by simp [entryClock,Nat.add_mod,Nat.mul_mod]
  have e3 : entryClock (4*i+3)=0 := by simp [entryClock,Nat.add_mod,Nat.mul_mod]
  have c0 : exitClock (4*i)=1 := by simp [exitClock,Nat.mul_mod]
  have c1 : exitClock (4*i+1)=0 := by simp [exitClock,Nat.add_mod,Nat.mul_mod]
  have c2 : exitClock (4*i+2)=0 := by simp [exitClock,Nat.add_mod,Nat.mul_mod]
  have c3 : exitClock (4*i+3)=1 := by simp [exitClock,Nat.add_mod,Nat.mul_mod]
  have t0 : (4*i)%(4*m)=4*i := Nat.mod_eq_of_lt (by omega)
  have t1 : (4*i+1)%(4*m)=4*i+1 := Nat.mod_eq_of_lt (by omega)
  have t2 : (4*i+1+1)%(4*m)=4*i+2 := by
    rw [Nat.mod_eq_of_lt (by omega : 4*i+1+1<4*m)]
  have t3 : (4*i+2+1)%(4*m)=4*i+3 := by
    rw [Nat.mod_eq_of_lt (by omega : 4*i+2+1<4*m)]
  have t4 : (4*i+3+1)%(4*m)=(4*(i+1))%(4*m) := by
    rw [show 4*i+3+1=4*(i+1) by omega]
  rw [e0,c0,t1] at h0
  rw [e1,c1,t2] at h1
  rw [e2,c2,t3] at h2
  rw [e3,c3,t4] at h3
  simpa only [blockMass,t0] using
    transparent_four_step_mass (Q (4*i)) (Q (4*i+1)) (Q (4*i+2))
      (Q (4*i+3)) (Q ((4*(i+1))%(4*m))) h0 h1 h2 h3

theorem blockMass_closes (m : Nat) (Q : Nat → List Nat) :
    blockMass m Q m=blockMass m Q 0 := by simp [blockMass]
#print axioms cycle_block_mass
#print axioms blockMass_closes
end NeutralNineCap.TransparentCycle
