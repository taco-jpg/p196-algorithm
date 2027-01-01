import P196.FoldedCarryTransducer.Definitions

namespace Fusion196.RobustChiralRing
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

def word (k : Fin 54) : List Nat :=
  let a := k.val / 6
  let b := 18-a
  ([[a,9,b],[a,b,9],[9,a,b],[9,b,a],[b,a,9],[b,9,a]] : List (List Nat)).getD (k.val%6) []

def q (k:Fin 54) (i:Nat) : Nat := (word k).getD (i%3) 0

def l (k:Fin 54) (i:Nat) : Nat :=
  if q k (i+2)=9 then q k (i+1)/10 else q k (i+2)/10

def h (k:Fin 54) (i:Nat) : Nat :=
  if q k i=9 then q k (i+1)/10 else q k i/10

def port (g:Fin 2) (k:Fin 54) (i:Nat) : State :=
  ⟨g.val,l k i,h k i,if g.val=0 then -1 else Int.ofNat ((q k (i+2)+h k i)%10),true⟩

def image (g:Fin 2) (k:Fin 54) (i:Nat) : Nat :=
  emit (port g k i) (q k i) (port g k (i+1)).high

def next (g:Fin 2) (k:Fin 54) : Fin 54 :=
  ((List.finRange 54).find? (fun j => decide (q j 0=image g k 0 ∧ q j 1=image g k 1 ∧ q j 2=image g k 2))).getD 0

theorem ring_transition : ∀ (g:Fin 2) (k:Fin 54) (i:Fin 3),
    Transition (port g k i.val) (q k i.val) (port g k (i.val+1)) := by decide

theorem ring_emits : ∀ (g:Fin 2) (k:Fin 54) (i:Fin 3),
    image g k i.val=q (next g k) i.val := by decide

theorem ring_high (k:Fin 54) : ∃ i:Fin 3, q k i.val>9 := by
  have H : ∀ j:Fin 54, q j 0>9 ∨ q j 1>9 ∨ q j 2>9 := by decide
  rcases H k with h0|h1|h2
  · exact ⟨0,h0⟩
  · exact ⟨1,h1⟩
  · exact ⟨2,h2⟩

theorem ring_nonexception (k:Fin 54) : ∃ i:Fin 3, q k i.val=9 := by
  have H : ∀ j:Fin 54, q j 0=9 ∨ q j 1=9 ∨ q j 2=9 := by decide
  rcases H k with h0|h1|h2
  · exact ⟨0,h0⟩
  · exact ⟨1,h1⟩
  · exact ⟨2,h2⟩

theorem q_mod (k:Fin 54) (i:Nat) : q k i=q k (i%3) := by simp [q]

theorem l_mod (k:Fin 54) (i:Nat) : l k i=l k (i%3) := by
  unfold l
  have h0 : (i+2)%3=(i%3+2)%3 := by omega
  have h1 : (i+1)%3=(i%3+1)%3 := by omega
  unfold q
  rw [←h0,←h1]

theorem h_mod (k:Fin 54) (i:Nat) : h k i=h k (i%3) := by
  unfold h q
  have h1 : (i+1)%3=(i%3+1)%3 := by omega
  simp [←h1]

theorem port_mod (g:Fin 2) (k:Fin 54) (i:Nat) : port g k i=port g k (i%3) := by
  unfold port
  rw [l_mod k i,h_mod k i]
  have h0 : q k (i+2)=q k (i%3+2) := by unfold q; congr 1;omega
  rw [h0]

theorem port_succ_mod (g:Fin 2) (k:Fin 54) (i:Nat) : port g k (i+1)=port g k (i%3+1) := by
  rw [port_mod g k (i+1),port_mod g k (i%3+1)]
  congr 1
  omega

theorem transition_all (g:Fin 2) (k:Fin 54) (i:Nat) :
    Transition (port g k i) (q k i) (port g k (i+1)) := by
  rw [port_mod g k i,q_mod k i,port_succ_mod g k i]
  exact ring_transition g k ⟨i%3,by omega⟩

theorem emits_all (g:Fin 2) (k:Fin 54) (i:Nat) :
    image g k i=q (next g k) i := by
  unfold image
  rw [port_mod g k i,q_mod k i,port_succ_mod g k i,q_mod (next g k) i]
  exact ring_emits g k ⟨i%3,by omega⟩

/-- A genuine local ring contains a high witness and a 9 witness after every
arbitrary sequence of original F/G clocks. This is not a finite decimal
seed: the actual exterior and true center still require compatible seams. -/
def orbit (clock : Nat→Fin 2) (k:Fin 54) : Nat→Fin 54
  |0=>k
  |t+1=>next (clock t) (orbit clock k t)

theorem orbit_local (clock:Nat→Fin 2) (k:Fin 54) (t i:Nat) :
    Transition (port (clock t) (orbit clock k t) i) (q (orbit clock k t) i)
      (port (clock t) (orbit clock k t) (i+1)) ∧
    emit (port (clock t) (orbit clock k t) i) (q (orbit clock k t) i)
      (port (clock t) (orbit clock k t) (i+1)).high=q (orbit clock k (t+1)) i := by
  exact ⟨transition_all _ _ _,emits_all _ _ _⟩

theorem orbit_high (clock:Nat→Fin 2) (k:Fin 54) (t:Nat) :
    (∃ i:Fin 3, q (orbit clock k t) i.val>9) ∧ (∃ i:Fin 3, q (orbit clock k t) i.val=9) :=
  ⟨ring_high _,ring_nonexception _⟩

#print axioms ring_transition
#print axioms ring_emits
#print axioms transition_all
#print axioms emits_all
#print axioms orbit_local
#print axioms orbit_high
end Fusion196.RobustChiralRing
