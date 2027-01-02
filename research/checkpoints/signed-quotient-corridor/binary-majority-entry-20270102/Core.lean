import Lean
set_option warningAsError true
namespace BinaryMajorityEntry

def bits : List Nat := [0,1]
def majority (a b c : Nat) : Nat := if a+b+c >= 2 then 1 else 0
def q (a b c : Nat) : Nat := 4*b+7*(a+c)
def h (a b c : Nat) : Nat := q a b c - 9*majority a b c
def forbidden (a b c d : Nat) : Bool :=
  ([ [0,0,1,0], [0,1,0,0], [0,1,1,1],
     [1,0,0,1], [1,1,1,0], [1,1,1,1] ] : List (List Nat)).contains [a,b,c,d]

theorem majority_table :
    bits.all (fun a => bits.all (fun b => bits.all (fun c =>
      bits.all (fun u => ((q a b c+u)/10 == majority a b c))))) = true := by decide

theorem flat_carry_table :
    bits.all (fun a => bits.all (fun b => bits.all (fun c =>
      bits.all (fun u =>
        ((18*b+u)/10 == b) &&
        ((16*b+a+c+u)/10 == b) &&
        ((12*b+3*(a+c)+u)/10 == b))))) = true := by decide

theorem hit_factor_table :
    bits.all (fun a => bits.all (fun b => bits.all (fun c => bits.all (fun d =>
      (decide (h a b c + h b c d >= 10) == forbidden a b c d))))) = true := by decide

theorem center_bit_recovery :
    bits.all (fun a => bits.all (fun b => bits.all (fun c =>
      (([2,4,9] : List Nat).contains (h a b c) == (b == 1)) &&
      decide (h a b c < 10)))) = true := by decide

theorem shifted_pair (r s u v x y : Nat)
    (hx : x = r+u) (hy : y = s+v) :
    x+y = (r+v)+(s+u) := by omega

theorem symmetric_carry_difference (u v a b : Int)
    (hu : 0 <= u ∧ u <= 1) (hv : 0 <= v ∧ v <= 1)
    (ha : 0 <= a ∧ a <= 1) (hb : 0 <= b ∧ b <= 1)
    (eq : u-v=10*(a-b)) : u=v ∧ a=b := by omega

theorem zero_mask_from_congruence (t k : Int)
    (ht : -2 <= t ∧ t <= 2) (he : t = 9*k) : t=0 := by omega

#print axioms majority_table
#print axioms flat_carry_table
#print axioms hit_factor_table
#print axioms center_bit_recovery
#print axioms shifted_pair
#print axioms symmetric_carry_difference
#print axioms zero_mask_from_congruence
end BinaryMajorityEntry
