import TernaryLowCenter
import GeneralScalarPortCharge
namespace Fusion196.TernaryTemporalCharge
open Agent107.FoldedTransducer Fusion196.TemporalPortCharge
open Fusion196.TernaryLowCenter
open Fusion196.GeneralScalarPortCharge (packed_add)
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

def port6 (j:Fin 3)(t:Nat):State:=
  if j.val=0 then (phase ⟨t%6,by omega⟩).p
  else ((phase ⟨t%6,by omega⟩).bp).getD (j.val-1) (initial 0)

theorem phase_port (t:Nat): (phase ⟨t%12,by omega⟩).p=port6 0 t:=by
  let i:Fin 12:=⟨t%12,by omega⟩
  have h:∀i:Fin 12,(phase i).p=port6 0 i.val:=by decide
  have he:(t%12)%6=t%6:=by omega
  simpa [i,port6,he] using h i

theorem port_shift (j:Fin 3)(a t:Nat):port6 j (6*a+t)=port6 j t:=by
  have he:(6*a+t)%6=t%6:=by omega
  simp only [port6,he]

theorem block_charge : ∀j:Fin 3, packed left (port6 j) 6 %9=6:=by decide

theorem charge (j:Fin 3)(k:Nat): packed left (port6 j) (6*k)%9=(6*(k:Int))%9:=by
  induction k with
  |zero=>rfl
  |succ k ih=>
    rw [Nat.mul_succ,packed_add]
    have he:∀t,t<6→port6 j (6*k+t)=port6 j t:=fun t _=>port_shift j k t
    rw [packed_congr left _ _ 6 he]
    rw [Int.add_emod,scale6_mod9,ih,block_charge]
    have hz:((k+1:Nat):Int)=(k:Int)+1:=by omega
    rw [hz,Int.mul_add,Int.add_emod]
    omega

/-- Every returning physical prefix into any spatial phase of the low
ternary body must return in a whole number of 18-clock periods. The
ordinary head's independent period-eight gate then gives 72 clocks. -/
theorem stationary_gate (j:Fin 3)(p:Nat→Nat→State)(q:Nat→Nat→Nat)(g:Nat→Nat)
    (k K:Nat)
    (hInit:∀t,t<6*k→p t 0=initial (g t))
    (hG:∀t,t<6*k→g t≤1)
    (hW:∀t,t<6*k→∀i,i<K→Transition (p t i) (q t i) (p t (i+1)))
    (hE:∀t,t<6*k→∀i,i<K→emit (p t i) (q t i) (p t (i+1)).high=q (t+1) i)
    (hD:∀t,t<6*k→∀i,i<K→(p t i).overflow≠0→0≤(p t i).delay)
    (hR:∀i,i<K→q (6*k) i=q 0 i)
    (hEnd:∀t,t<6*k→p t K=port6 j t):
    k%3=0:=by
  have h:=repeated_prefix_mod9 p q g k K hInit hG hW hE hD hR K (by omega)
  rw [packed_congr left _ _ _ hEnd,charge] at h
  omega

theorem combined_period (k:Nat)(h3:k%3=0)(h8:(6*k)%8=0):(6*k)%72=0:=by omega

#print axioms phase_port
#print axioms block_charge
#print axioms charge
#print axioms stationary_gate
#print axioms combined_period
end Fusion196.TernaryTemporalCharge
