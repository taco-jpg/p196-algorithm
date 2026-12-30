import P196.Boundaries.PeriodicCaps.PeriodicCapGluing.First228
import P196.Boundaries.Seam76.LiteralBridge.AlternatingTransport

/-! Finite data for the actual spatial-four LEFT cap at free width twenty.
The generic normalization charge theorem is reused from d64b's published
AlternatingTransport. Both directional bulk digits remain distinct.
No returning cap, and no seventy-six-periodic cap word, is assumed. -/
namespace SpatialFourLeftCharge
open N228SpatialFourBulk PeriodicCapGluing.SpatialFour N76LiteralBridge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.AlternatingCharge Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

def slopes : List Int := [0,2,0,2,0,2,0,-2,0,2,0,2,0,2,0,-2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,-2,0,2,0,2,0,2,0,-2,0,2,0,2,0,2,0,-2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,2,0,-2]
def shifts : List (List Int) := [
  [3,2,8,1,4,10,10,0,1,1,9,0,0,10,6,7,6,10,1,1,10,0,9,10,10,10,9,1,0,0,9,10,3,1,6,10,6,6,7,1,1,1,8,9,3,10,0,1,5,10,10,10,2,1,1,0,3,10,5,1,2,10,0,0,2,1,1,1,5,1,5,1,2,1,8,2],
  [8,1,7,0,10,0,0,0,0,0,4,1,1,0,0,3,1,0,2,2,4,10,4,0,0,0,3,0,10,10,10,0,8,0,5,9,1,10,1,0,0,0,3,10,4,10,10,0,0,0,0,0,7,8,7,1,4,0,10,0,8,0,1,1,7,0,0,0,6,2,10,0,1,0,3,6],
  [7,0,2,1,0,1,5,7,6,1,5,2,6,10,10,3,2,1,7,1,3,9,5,1,5,10,2,10,5,0,4,10,7,10,0,10,2,10,0,10,6,1,4,0,9,6,5,1,1,1,5,10,6,8,8,2,9,10,9,10,9,1,6,0,6,10,6,1,0,1,9,10,7,1,4,6],
  [2,1,3,2,5,0,4,7,7,2,10,1,5,9,5,7,7,0,6,0,9,10,10,0,4,9,8,0,6,1,3,9,2,0,1,0,7,6,6,0,7,2,9,10,8,6,6,2,6,0,4,9,1,1,2,1,8,9,4,0,3,0,5,10,1,0,7,2,10,0,4,0,8,2,9,2]
]
def residues : List (List Int) := [
  [8,3,8,8,6,4,7,10,2,1,3,9,7,0,10,6,6,6,0,1,3,10,9,9,6,10,8,9,8,0,0,9,6,3,7,6,0,6,5,7,4,1,3,8,3,3,4,0,1,5,9,10,8,2,8,1,2,3,5,5,0,2,3,0,0,2,5,1,3,5,0,5,0,2,5,8],
  [0,8,6,7,3,10,9,0,0,0,0,4,9,1,2,0,3,1,2,2,6,4,7,4,8,0,0,3,6,10,8,10,9,8,5,5,8,1,8,1,2,0,0,3,5,4,2,10,9,0,0,0,0,7,5,7,4,4,8,10,9,8,5,1,3,7,3,0,0,6,3,10,9,1,2,3],
  [9,7,3,2,5,0,1,5,8,6,2,5,1,6,0,10,5,2,5,7,4,3,4,5,0,5,9,2,3,5,10,4,7,7,2,0,10,2,6,0,10,6,2,4,8,9,10,5,0,1,3,5,9,6,7,8,7,9,6,9,6,9,8,6,1,6,0,6,2,0,1,9,6,7,4,4],
  [6,2,5,3,8,5,10,4,10,7,5,10,10,5,8,5,8,7,3,6,1,9,6,10,9,4,6,8,5,6,2,3,4,2,4,1,2,7,3,6,1,7,5,9,6,8,1,6,3,6,1,4,6,1,10,2,5,8,3,4,8,3,6,5,9,1,2,7,5,10,9,4,8,8,7,9]
]
def alpha (t : Nat) : Int := slopes.getD (t%76) 0
def delta (t s : Nat) : Int := (shifts.getD (s%4) []).getD (t%76) 0
def rho (t s : Nat) : Int := (residues.getD (s%4) []).getD (t%76) 0

private theorem checked_word_charge : ∀ t : Fin 76, ∀ s : Fin 4,
    alternatingSum (word t.val s.val)=0 := by decide +kernel

private theorem checked_frame_data : ∀ t : Fin 76, ∀ s : Fin 4, ∀ h : Fin 2,
    highGuard (leftFrameAt t.val s.val) h.val=true →
      Geometry (leftFrameAt t.val s.val) (N228SpatialFourBulk.lowIn t.val s.val) h.val ∧
      slope (leftFrameAt t.val s.val) h.val=alpha t.val ∧
      offset (leftFrameAt t.val s.val) 24 (N228SpatialFourBulk.lowIn t.val s.val) h.val % 11=
        delta t.val s.val := by
  unfold Geometry
  decide +kernel

private theorem checked_slopes : ∀ t : Fin 76,
    (alpha t.val=0 ∨ alpha t.val=2 ∨ alpha t.val= -2) ∧
    (t.val%2=0 → alpha t.val=0) := by decide +kernel

private theorem checked_residues : ∀ t : Fin 76, ∀ s : Fin 4,
    (alpha t.val * rho t.val s.val + delta t.val s.val)%11=rho (t.val+1) s.val ∧
    0≤rho t.val s.val ∧ rho t.val s.val<11 := by decide +kernel

theorem word_charge (t s : Nat) : alternatingSum (word t s)=0 := by
  have h := checked_word_charge ⟨t%76,Nat.mod_lt _ (by decide)⟩
    ⟨s%4,Nat.mod_lt _ (by decide)⟩
  simpa only [word,cell,Nat.add_mod,Nat.mod_mod] using h

theorem frame_data (t s h : Nat) (hh : h<2)
    (hg : highGuard (leftFrameAt t s) h=true) :
    Geometry (leftFrameAt t s) (N228SpatialFourBulk.lowIn t s) h ∧
    slope (leftFrameAt t s) h=alpha t ∧
    offset (leftFrameAt t s) 24 (N228SpatialFourBulk.lowIn t s) h %11=delta t s := by
  revert hg
  have hc := checked_frame_data ⟨t%76,Nat.mod_lt _ (by decide)⟩
    ⟨s%4,Nat.mod_lt _ (by decide)⟩ ⟨h,hh⟩
  simpa only [leftFrameAt,PeriodicCapGluing.leftFrame,N228SpatialFourBulk.lowIn,
    N228SpatialFourBulk.highIn,lowDigit,highDigit,cell,alpha,delta,
    Nat.add_mod,Nat.mod_mod] using hc

theorem alpha_cases (t : Nat) : alpha t=0 ∨ alpha t=2 ∨ alpha t= -2 := by
  have h := (checked_slopes ⟨t%76,Nat.mod_lt _ (by decide)⟩).1
  simpa only [alpha,Nat.mod_mod] using h

theorem alpha_even (t : Nat) (he : t%2=0) : alpha t=0 := by
  have hm : (t%76)%2=0 := by omega
  have h := (checked_slopes ⟨t%76,Nat.mod_lt _ (by decide)⟩).2 hm
  simpa only [alpha,Nat.mod_mod] using h

theorem rho_step (t s : Nat) :
    (alpha t * rho t s + delta t s)%11=rho (t+1) s := by
  have h := (checked_residues ⟨t%76,Nat.mod_lt _ (by decide)⟩
    ⟨s%4,Nat.mod_lt _ (by decide)⟩).1
  simpa only [alpha,delta,rho,Nat.add_mod,Nat.mod_mod] using h

theorem rho_range (t s : Nat) : 0≤rho t s ∧ rho t s<11 := by
  have h := (checked_residues ⟨t%76,Nat.mod_lt _ (by decide)⟩
    ⟨s%4,Nat.mod_lt _ (by decide)⟩).2
  simpa only [rho,Nat.mod_mod] using h

theorem rho_mod228 (t s : Nat) : rho (t%228) s=rho t s := by
  have hm : (t%228)%76=t%76 := by omega
  simp only [rho,hm]

#print axioms word_charge
#print axioms frame_data
#print axioms alpha_even
#print axioms rho_step
#print axioms rho_mod228
end SpatialFourLeftCharge
