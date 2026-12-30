import P196.Boundaries.PeriodicCaps.SpatialFourLeftCharge.Data
import P196.Periodic.AffineReturns.EvenPeriodReset.Core

/-! Exact alternating-charge data for the original neutral-nine LEFT20
window. The checked phase slopes, generic physical charge theorem, and
cyclic scalar reset are reused. The neutral interface transmits its actual
low carry; its high inlet is complementary. Original prefix guards remain.
This file asserts no cap existence. -/
namespace NeutralNineLeftCharge
open N76LiteralBridge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.AlternatingCharge Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The complete synthetic window of the neutral LEFT constructor.
The accepted-edge theorem binds c to the actual low exit. -/
def leftFrameAt (t c : Nat) :=
  PeriodicCapGluing.leftFrame (tableFrame (t%76)) (1-c) (9*(1-c)) (9*c) 9

def leftCarry (P : List Nat) (t : Nat) : Nat :=
  exitCarry (P++[9,9]) (tableFrame (t%76)).lowIn

/-- All228 cap rows are independent. Only frame labels reduce modulo76;
the final target is the actual row0. -/
def LeftCaps228 (P : Nat → List Nat) : Prop :=
  ∀ t, t<228 → Accept (leftFrameAt t (leftCarry (P t) t))
    (P t++[9,9]) (P ((t+1)%228)++[9,9])

def shifts : List Int :=
  [5,1,5,1,2,0,2,9,9,1,7,1,3,10,8,5,4,0,4,1,1,10,7,0,2,10,0,0,8,0,1,10,5,0,3,10,4,8,9,0,9,1,6,10,6,8,8,1,3,0,2,10,4,10,10,1,6,10,7,0,0,0,3,0,4,0,9,1,8,1,7,0,10,1,6,4]
def residues : List Int :=
  [3,5,0,5,0,2,4,2,5,9,8,7,4,3,5,8,0,4,8,4,9,1,1,7,3,2,3,0,0,8,5,1,1,5,10,3,5,4,0,9,7,9,8,6,0,6,7,8,6,3,6,2,3,4,2,10,10,6,0,7,3,0,0,3,6,4,8,9,8,8,6,7,3,10,10,6]
def delta (t : Nat) : Int := shifts.getD (t%76) 0
def rho (t : Nat) : Int := residues.getD (t%76) 0

/-- Actual high-exit branches retain the physical guard. The offset is
independent of the transmitted neutral carry modulo11. -/
def FrameFacts (t : Nat) : Prop :=
  ∀ c h : Fin 2, highGuard (leftFrameAt t c.val) h.val=true →
    Geometry (leftFrameAt t c.val) c.val h.val ∧
    slope (leftFrameAt t c.val) h.val=SpatialFourLeftCharge.alpha t ∧
    offset (leftFrameAt t c.val) 22 c.val h.val%11=delta t

private theorem checked_low_in : ∀ t : Fin 76,
    (tableFrame t.val).lowIn≤1 := by decide +kernel

private theorem checked_residues : ∀ t : Fin 76,
    (SpatialFourLeftCharge.alpha t.val*rho t.val+delta t.val)%11=rho (t.val+1) ∧
    0≤rho t.val ∧ rho t.val<11 := by decide +kernel

theorem low_in_bound (t : Nat) : (tableFrame (t%76)).lowIn≤1 :=
  checked_low_in ⟨t%76,Nat.mod_lt _ (by decide)⟩

theorem rho_step (t : Nat) :
    (SpatialFourLeftCharge.alpha t*rho t+delta t)%11=rho (t+1) := by
  have h := (checked_residues ⟨t%76,Nat.mod_lt _ (by decide)⟩).1
  simpa only [SpatialFourLeftCharge.alpha,delta,rho,Nat.add_mod,Nat.mod_mod] using h

theorem rho_range (t : Nat) : 0≤rho t ∧ rho t<11 := by
  have h := (checked_residues ⟨t%76,Nat.mod_lt _ (by decide)⟩).2
  simpa only [rho,Nat.mod_mod] using h

theorem rho_mod228 (t : Nat) : rho (t%228)=rho t := by
  have hm : (t%228)%76=t%76 := by omega
  simp only [rho,hm]

#print axioms low_in_bound
#print axioms rho_step
#print axioms rho_mod228
end NeutralNineLeftCharge
