import W20Spatial.Trace
import CompactSpatialTwelveRing

/-! Signed delay and both actual carries for the original Step.
The temporal charge uses the original Time240 cycle, including239-to-zero.
Its cap consequence is a necessary congruence, not a cap existence claim. -/
namespace Rec0Rotation.CompactPortCharge
open W20Spatial
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def delta (t : Nat) : Int :=
  if t%4=0 then -1 else if t%4=2 then 1 else 0

/-- The exact scalar balance before any temporal or spatial summation. -/
theorem step_balance (t : Nat) (p q : Port) (x y : Nat)
    (h : Step t p x y q) :
    (y : Int)-2*(x : Int) =
      (p.lo : Int)-10*(p.hi : Int)-10*(q.lo : Int)+(q.hi : Int) +
        delta t*((p.delay : Int)-(q.delay : Int)) := by
  rcases h with ⟨hp,hx,hy,hlo,hhi,he,hb⟩
  have hu := Nat.mod_add_div (x+p.lo) 10
  have hv := Nat.mod_add_div (x+q.hi) 10
  rw [hlo] at hu
  rw [hhi] at hv
  have htwo : t%2=(t%4)%2 := by omega
  have hphase : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  rcases hphase with ht | ht | ht | ht
  all_goals
    simp [delta,Emit,W20Spatial.Bind,W20ScalarT240.clock,
      W20ScalarT240.advance,htwo,ht] at he hb ⊢
  all_goals omega

/-- Chronological weight: the term at time t has weight2^(n-1-t). -/
def weighted (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => 2*weighted f n+f n

def portWeight (t : Nat) (p : Port) : Int :=
  (p.lo : Int)-(p.hi : Int)+delta t*(p.delay : Int)

private def timeAt (t : Nat) : Time := ⟨t%240,by omega⟩

def charge (p : Profile) : Int :=
  weighted (fun t => portWeight (timeAt t).val (p (timeAt t))) 240

def crossCarry (p q : Profile) : Int :=
  weighted (fun t => ((p (timeAt t)).hi : Int)+((q (timeAt t)).lo : Int)) 240

private theorem tick_timeAt (t : Nat) :
    tick (timeAt t)=timeAt (t+1) := by
  apply Fin.ext
  change (t%240+1)%240=(t+1)%240
  omega

private theorem telescope (a b k z : Nat → Int)
    (h : ∀ t, z (t+1)-2*z t=a t-b t-9*k t) (n : Nat) :
    weighted b n-weighted a n+9*weighted k n =
      ((2^n : Nat) : Int)*z 0-z n := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    have he := h n
    have hp : ((2^(n+1) : Nat) : Int)=2*((2^n : Nat) : Int) := by
      rw [Nat.pow_succ]
      omega
    simp only [weighted]
    rw [hp]
    simp only [Int.mul_assoc]
    omega

/-- Exact cyclic identity for one SAME original column and both boundary profiles. -/
theorem link_weighted_balance (p q : Profile) (x : Column)
    (h : Link p x q) :
    charge q-charge p+9*crossCarry p q =
      (((2^240 : Nat) : Int)-1)*(x 0 : Int) := by
  let a : Nat → Int := fun t => portWeight (timeAt t).val (p (timeAt t))
  let b : Nat → Int := fun t => portWeight (timeAt t).val (q (timeAt t))
  let k : Nat → Int := fun t =>
    ((p (timeAt t)).hi : Int)+((q (timeAt t)).lo : Int)
  let z : Nat → Int := fun t => (x (timeAt t) : Int)
  have he (t : Nat) : z (t+1)-2*z t=a t-b t-9*k t := by
    have hs := step_balance (timeAt t).val (p (timeAt t)) (q (timeAt t))
      (x (timeAt t)) (x (tick (timeAt t))) (h (timeAt t))
    rw [tick_timeAt] at hs
    simp only [Int.mul_sub] at hs
    dsimp only [a,b,k,z,portWeight,timeAt] at hs ⊢
    omega
  have ht := telescope a b k z he 240
  change charge q-charge p+9*crossCarry p q =
    ((2^240 : Nat) : Int)*(x 0 : Int)-(x 0 : Int) at ht
  simpa only [Int.sub_mul,Int.one_mul] using ht

/-- The original finite240 cycle makes the signed charge spatially invariant mod9. -/
theorem link_charge_mod_nine (p q : Profile) (x : Column)
    (h : Link p x q) :
    charge p%9=charge q%9 := by
  have hb := link_weighted_balance p q x h
  have hd : (((2^240 : Nat) : Int)-1) =
      9*(((2^240-1)/9 : Nat) : Int) := by
    decide +kernel
  rw [hd,Int.mul_assoc] at hb
  omega

/-- Every finite original cap preserves the charge of its actual two endpoints. -/
theorem finite_cap_charge_mod_nine (n : Nat)
    (P : Nat → Profile) (X : Nat → Column)
    (h : ∀ r, r<n → Link (P r) (X r) (P (r+1))) :
    charge (P 0)%9=charge (P n)%9 := by
  revert h
  induction n with
  | zero =>
    intro h
    rfl
  | succ n ih =>
    intro h
    have hprev := ih (fun r hr => h r (by omega))
    exact hprev.trans (link_charge_mod_nine (P n) (P (n+1)) (X n)
      (h n (by omega)))

/-- The new twelve-time cut0 has zero residue; this is no mod9 rejection. -/
theorem ring_cut_zero_charge :
    weighted (fun t => portWeight t
      (CompactSpatialTwelveRing.ringPort ⟨t%12,by omega⟩ 0)) 12 = -6282 ∧
    charge (CompactSpatialTwelveRing.ringProfile 0)%9=0 := by
  decide +kernel

#print axioms step_balance
#print axioms link_weighted_balance
#print axioms link_charge_mod_nine
#print axioms finite_cap_charge_mod_nine
#print axioms ring_cut_zero_charge
end Rec0Rotation.CompactPortCharge
