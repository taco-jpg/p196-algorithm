import Std
namespace Opp9TwoTipTiming
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000

def emit (x a : Nat) : Nat := 2*x+1+a
def norm (z : Nat) : Nat := min z (18-z)
def gf (x : Nat) : Nat := 8-x
def ff (x a : Nat) : Nat := norm (emit x a)
def dist (x y : Nat) : Nat := max x y-min x y
def straddle (x y : Nat) : Prop :=
  (x≤3 ∧ 5≤y) ∨ (y≤3 ∧ 5≤x)
def coherent (x y a b : Nat) : Prop :=
  (emit x a<9 ∧ emit y b<9) ∨
  (9<emit x a ∧ 9<emit y b)
def extremeFour (x y : Nat) : Prop :=
  (x=4 ∧ (y≤1 ∨ 7≤y)) ∨ (y=4 ∧ (x≤1 ∨ 7≤x))
instance (x y : Nat) : Decidable (straddle x y) := by unfold straddle; infer_instance
instance (x y a b : Nat) : Decidable (coherent x y a b) := by unfold coherent; infer_instance
instance (x y : Nat) : Decidable (extremeFour x y) := by unfold extremeFour; infer_instance

theorem g_distance : ∀ x y : Fin 9, dist (gf x.val) (gf y.val)=dist x.val y.val := by decide

theorem g_straddle : ∀ x y : Fin 9,
    straddle x.val y.val → straddle (gf x.val) (gf y.val) := by decide

theorem straddle_no_flat : ∀ x y : Fin 9, ∀ a b : Fin 2,
    straddle x.val y.val → ¬coherent x.val y.val a.val b.val := by decide

theorem flat_expand : ∀ x y : Fin 9, ∀ a b : Fin 2,
    coherent x.val y.val a.val b.val →
    2*dist x.val y.val ≤ dist (ff x.val a.val) (ff y.val b.val)+1 := by decide

theorem adjacent_bits : ∀ x y : Fin 9, ∀ a b : Fin 2,
    y.val=x.val+1 →
    coherent x.val y.val a.val b.val →
    dist (ff x.val a.val) (ff y.val b.val)=1 →
    a.val=1 ∧ b.val=0 := by decide

theorem separated_large_pair : ∀ x y : Fin 9, ∀ a b : Fin 2,
    x.val≠4 → y.val≠4 → 2≤dist x.val y.val →
    coherent x.val y.val a.val b.val →
    ¬straddle (ff x.val a.val) (ff y.val b.val) →
    ((min x.val y.val=1 ∧ max x.val y.val=3) ∨
     (min x.val y.val=6 ∧ max x.val y.val=8)) ∧
    extremeFour (ff x.val a.val) (ff y.val b.val) := by decide

theorem g_extreme_four : ∀ x y : Fin 9,
    extremeFour x.val y.val → extremeFour (gf x.val) (gf y.val) := by decide

theorem extreme_four_forces_pop : ∀ x y : Fin 9, ∀ a b : Fin 2,
    extremeFour x.val y.val →
    coherent x.val y.val a.val b.val →
    straddle (ff x.val a.val) (ff y.val b.val) := by decide

/-- In a coherent no-pop phase with distance one and the required
    ordered bits (1,0), the smaller normalized tip follows this table. -/
def stableF (i : Nat) : Option Nat :=
  if coherent i (i+1) 1 0
  then some (min (ff i 1) (ff (i+1) 0))
  else none

def tableF (i : Nat) : Option Nat :=
  match i with
  | 0 => some 2 | 1 => some 4 | 2 => some 6 | 3 => none
  | 4 => some 7 | 5 => some 5 | 6 => some 3 | 7 => some 1
  | _ => none

theorem stable_flat_table : ∀ i : Fin 8, stableF i.val=tableF i.val := by decide

def stableGF (i : Nat) : Option Nat := stableF (7-i)
def iterateGF : Nat → Nat → Option Nat
  | 0,i => some i
  | n+1,i => (stableGF i).bind (iterateGF n)

theorem eight_GFs : ∀ i : Fin 8, iterateGF 8 i.val=none := by decide

#print axioms g_distance
#print axioms g_straddle
#print axioms straddle_no_flat
#print axioms flat_expand
#print axioms adjacent_bits
#print axioms separated_large_pair
#print axioms g_extreme_four
#print axioms extreme_four_forces_pop
#print axioms stable_flat_table
#print axioms eight_GFs
end Opp9TwoTipTiming
