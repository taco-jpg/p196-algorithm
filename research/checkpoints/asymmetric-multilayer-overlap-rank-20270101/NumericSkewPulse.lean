import Std
set_option autoImplicit false
namespace NumericSkewPulse

def left (a b c : Int) := a-10*b+100*c
def right (a b c : Int) := 100*a-10*b+c

theorem endpoint_totals :
    left 10 101 10=0 ∧ right 10 101 10=0 ∧
    left 0 0 0=0 ∧ right 0 0 0=0 := by decide

theorem complementary_tail (a b c : Int) :
    100*(10-a)-10*(101-b)+(10-c) = -right a b c := by
  unfold right
  omega

theorem delta_A (a b c : Int) :
    left (a-1) b c = left a b c-1 ∧
    right (a-1) b c = right a b c-100 := by
  unfold left right
  omega

theorem delta_B (a b c : Int) :
    left a (b-1) c = left a b c+10 ∧
    right a (b-1) c = right a b c+10 := by
  unfold left right
  omega

theorem delta_C (a b c : Int) :
    left a b (c-1) = left a b c-100 ∧
    right a b (c-1) = right a b c-1 := by
  unfold left right
  omega

theorem group_bounds (g k : Int) (hg : -9≤g ∧ g≤0)
    (hk : 0≤k ∧ k≤5) :
    -109≤g-1+10*k ∧ g-1+10*k≤109 ∧
    -109≤g-100+10*k ∧ g-100+10*k≤109 := by omega

theorem group_bounds_second (g k : Int) (hg : -9≤g ∧ g≤0)
    (hk : 0≤k ∧ k≤6) :
    -109≤g-51+10*k ∧ g-51+10*k≤109 := by omega

theorem ten_group_reset :
    (-51+50 : Int)=-1 ∧ -9-51+60=0 := by decide

theorem reflection_axis (e H j u : Int) :
    (e*j-1)+(e*(H-1-j)+u-1)=e*(H-1)+u-2 := by
  rw [Int.mul_sub, Int.mul_sub]
  omega

/-- Local Euclidean decomposition, with the real non-carry guard. -/
theorem cap_balance (B t a z n : Int) (hn : n=B*t+a)
    (_ha : 0≤a+z ∧ a+z<B) : n+z=B*t+(a+z) := by omega

/-- In the checked first bad interval, no one constant high-block offset
    can keep both 14 and 979, and their -100 images, in [0,999]. -/
theorem checked_margin_obstruction (k : Int)
    (h1 : 0≤14+k-100) (h2 : 979+k≤999) : False := by omega

def excluded (J d : Nat) := 436*J*10^d

theorem union_count_strict (J d : Nat) (hc : 436*J<10^(3+d)) :
    excluded J d<10^(3+2*d) := by
  have hp : 0<10^d := Nat.pow_pos (by decide)
  have h := Nat.mul_lt_mul_of_pos_right hc hp
  rw [show 3+2*d=(3+d)+d by omega, Nat.pow_add]
  exact h

/-- At least one of the ten equal-size prefix children preserves strict
    total bad count < candidate count. -/
theorem prefix_child (k a b c d e f g h i j : Nat)
    (hs : a+b+c+d+e+f+g+h+i+j<10*k) :
    a<k ∨ b<k ∨ c<k ∨ d<k ∨ e<k ∨ f<k ∨
    g<k ∨ h<k ∨ i<k ∨ j<k := by omega

theorem actual_selected_constants :
    (436*7019 : Nat)<10^7 ∧ 3+2*4=11 ∧
    86>20 ∧ 128≤301 ∧ 518≤7019 := by decide

/-- Nonzero trimmed leading coefficient opposite a constant divisible by
    ten, with lower-term magnitude bound: the numeric null is impossible.
    The geometric finite-sum bound is the paper adapter. -/
theorem small_anti_null (a lead tail X : Int)
    (ha : a%10=0) (hn : a≠0) (hr : lead = -a)
    (hX : 0<X) (ht : -10*(X-1)≤tail ∧ tail≤10*(X-1))
    (hz : lead*X+tail=0) : False := by
  have hA : a≤-10 ∨ 10≤a := by omega
  rcases hA with h | h
  · have hl : 10≤lead := by omega
    have hm := Int.mul_le_mul_of_nonneg_right hl (Int.le_of_lt hX)
    omega
  · have hl : lead≤-10 := by omega
    have hm := Int.mul_le_mul_of_nonneg_right hl (Int.le_of_lt hX)
    have hf : (-10 : Int)*X = -(10*X) := by omega
    omega

#print axioms small_anti_null
#print axioms endpoint_totals
#print axioms complementary_tail
#print axioms delta_A
#print axioms delta_B
#print axioms delta_C
#print axioms group_bounds
#print axioms group_bounds_second
#print axioms ten_group_reset
#print axioms reflection_axis
#print axioms cap_balance
#print axioms checked_margin_obstruction
#print axioms union_count_strict
#print axioms prefix_child
#print axioms actual_selected_constants
end NumericSkewPulse
