import TemporalPortCharge
namespace Fusion196.ScalarTwoClockCharge
open Agent107.FoldedTransducer Fusion196.TemporalPortCharge
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def flag (r:Fin 9) (t:Nat) : Nat :=
  ([0,0,1,0,1,0,1,0,1]:List Nat).getD ((t+r.val)%9) 0
def scalarPort (r:Fin 9) (s:Fin 2) (t:Nat) : State :=
  let b := if (t+s.val)%2=0 then 0 else 1
  ⟨flag r t,b,b,if flag r t=0 then -1 else if b=0 then 6 else 3,true⟩

theorem charge18 : ∀ (r:Fin 9) (s:Fin 2),
    packed left (scalarPort r s) 18 % 9 ≠ 0 := by decide

theorem charge36 : ∀ (r:Fin 9) (s:Fin 2),
    packed left (scalarPort r s) 36 % 9 ≠ 0 := by decide

theorem charge54 : ∀ (r:Fin 9) (s:Fin 2),
    packed left (scalarPort r s) 54 % 9 = 0 := by decide

/-- No arbitrary-width stationary true exterior into either phase of the
matched scalar 6/12 cycle over eighteen clocks of this primitive-nine
calendar. This is an exact cut-charge obstruction, not a spatial search. -/
theorem no_stationary18 (r:Fin 9) (s:Fin 2)
    (p:Nat→Nat→State) (q:Nat→Nat→Nat) (K:Nat)
    (hi:∀t,t<18→p t 0=initial (flag r t))
    (hg:∀t,t<18→flag r t≤1)
    (hw:∀t,t<18→∀i,i<K→Transition (p t i) (q t i) (p t (i+1)))
    (he:∀t,t<18→∀i,i<K→emit (p t i) (q t i) (p t (i+1)).high=q (t+1) i)
    (hd:∀t,t<18→∀i,i<K→(p t i).overflow≠0→0≤(p t i).delay)
    (hr:∀i,i<K→q 18 i=q 0 i)
    (hs:∀t,t<18→p t K=scalarPort r s t) : False := by
  have h := repeated_prefix_mod9 p q (flag r) 3 K hi hg hw he hd hr K (Nat.le_refl K)
  rw [packed_congr left (fun t=>p t K) (scalarPort r s) 18 hs] at h
  exact charge18 r s h

theorem no_stationary36 (r:Fin 9) (s:Fin 2)
    (p:Nat→Nat→State) (q:Nat→Nat→Nat) (K:Nat)
    (hi:∀t,t<36→p t 0=initial (flag r t))
    (hg:∀t,t<36→flag r t≤1)
    (hw:∀t,t<36→∀i,i<K→Transition (p t i) (q t i) (p t (i+1)))
    (he:∀t,t<36→∀i,i<K→emit (p t i) (q t i) (p t (i+1)).high=q (t+1) i)
    (hd:∀t,t<36→∀i,i<K→(p t i).overflow≠0→0≤(p t i).delay)
    (hr:∀i,i<K→q 36 i=q 0 i)
    (hs:∀t,t<36→p t K=scalarPort r s t) : False := by
  have h := repeated_prefix_mod9 p q (flag r) 6 K hi hg hw he hd hr K (Nat.le_refl K)
  rw [packed_congr left (fun t=>p t K) (scalarPort r s) 36 hs] at h
  exact charge36 r s h

#print axioms charge18
#print axioms charge36
#print axioms charge54
#print axioms no_stationary18
#print axioms no_stationary36
end Fusion196.ScalarTwoClockCharge
