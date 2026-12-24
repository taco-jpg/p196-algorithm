import P196.N228ClosingPrefix844.Scalars

namespace N228ClosingPrefix817.Finite
open N228ClosingPrefix844.Finite
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def D (s : Fin 2) : Nat := if s.val=0 then 5 else 14

theorem third_eight_checked : ∀ s z : Fin 2, ∀ d : Fin 19, ∀ k : Fin 2,
    (d.val+(B z+A s/10)/10)%10+(B z+(d.val+k.val)/10)%10=8 →
    d.val=5 ∨ d.val=14 := by decide +kernel

def X (d e l k : Nat) : Nat :=
  (e+(d+l)/10)%10+(d+(e+k)/10)%10

def Y (d e f l h : Nat) : Nat :=
  (f+(e+(d+l)/10)/10)%10+(e+(f+h)/10)%10

theorem fourth_bound_checked : ∀ d l : Fin 2, ∀ e : Fin 19, ∀ k : Fin 2,
    X (D d) e.val l.val k.val ≤ 15 := by decide +kernel

theorem fourth_next_checked : ∀ d l : Fin 2, ∀ e f : Fin 19, ∀ h : Fin 2,
    let x := X (D d) e.val l.val ((f.val+h.val)/10)
    let y := Y (D d) e.val f.val l.val h.val
    (x=15 → y≤9) ∧ (10≤x → x≤14 → x≤y+6 ∧ y≤x+5) := by
  decide +kernel

/-- The141 necessary returned quartets include all short-width boundary cases. -/
def Allowed (z w : Nat) : Prop :=
  w≤18 ∧
  ((z≤9 ∧ ((z%2=0 ∧ (w=9 ∨ z+9≤w)) ∨ (z%2=1 ∧ w≤z+11))) ∨
   (z=10 ∧ 1≤w) ∨ (z=11 ∧ w=0) ∨ (w=5 ∧ z≤10 ∧ z%2=0))

instance (z w : Nat) : Decidable (Allowed z w) := by
  unfold Allowed
  infer_instance

theorem returned_family_checked : ∀ x : Fin 16, ∀ e : Fin 19, ∀ h : Fin 2,
    (x.val+(e.val+h.val)/10)/10=1 →
    (x.val=15 → e.val≤9) →
    (10≤x.val → x.val≤14 → x.val≤e.val+6 ∧ e.val≤x.val+5) →
    Allowed (x.val%10+(x.val+(e.val+h.val)/10)%10)
      ((e.val+x.val/10)%10+(e.val+h.val)%10) := by
  decide +kernel

theorem short_family_checked : ∀ x : Fin 16, x.val/10=1 →
    Allowed (x.val%10+x.val%10) 5 := by decide +kernel

#print axioms third_eight_checked
#print axioms fourth_bound_checked
#print axioms fourth_next_checked
#print axioms returned_family_checked
#print axioms short_family_checked
end N228ClosingPrefix817.Finite
