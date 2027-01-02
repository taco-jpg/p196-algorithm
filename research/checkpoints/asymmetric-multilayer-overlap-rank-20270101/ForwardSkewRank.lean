import Std
set_option autoImplicit false
namespace ForwardSkewRank

/-- Both forward raw edits remain in the strict G/F carry sector. -/
theorem join_chart (t s : Int) (ht : -1≤t ∧ t≤1) (hs : -1≤s ∧ s≤1) :
    10≤15+t ∧ 15+t≤18 ∧ 10≤16+s ∧ 16+s≤18 ∧
    0≤7+t ∧ 7+t≤8 ∧ 10≤13+t+s ∧ 13+t+s≤18 ∧
    0≤7+s ∧ 7+s≤8 := by omega

theorem grow_join (t s : Int) :
    (15+t-9)+(10-9)=7+t ∧
    (16+s-9)+(15+t-9)=13+t+s ∧
    0+(16+s-9)=7+s := by omega

theorem flat_join (t s : Int) :
    2*(7+t)+1=15+2*t ∧
    2*(13+t+s)-20=6+2*(t+s) ∧
    2*(7+s)+1=15+2*s := by omega

theorem source_digit_capacity (x y t : Int)
    (hx : 0≤x ∧ x≤9) (hy : 0≤y ∧ y≤9)
    (hq : 15≤x+y ∧ x+y≤16) (ht : -1≤t ∧ t≤1) :
    (0≤x+t ∧ x+t≤9) ∨ (0≤y+t ∧ y+t≤9) := by omega

/-- Symmetric, rather than samefold antisymmetric, modular generator. -/
theorem plus_generator (Q a b c d k l : Int)
    (hb : b=10*a+Q*k) (hc : c=10*d+Q*l) :
    (b+d)-10*(a+c) = -99*d+Q*(k-10*l) := by
  calc
    (b+d)-10*(a+c) = (b-10*a)-10*(c-10*d)-99*d := by omega
    _ = Q*k-10*(Q*l)-99*d := by rw [hb,hc]; omega
    _ = -99*d+Q*(k-10*l) := by
      simp only [Int.mul_sub]
      rw [Int.mul_left_comm 10 Q l]
      omega

/-- A rank-null palindromic change in the physical reduced quotient
becomes a signed anti-reciprocal change after division. -/
theorem anti_transfer (X Y S A B : Int) (hY : Y-1=(X-1)*S) :
    (Y*A+B)-(A+Y*B)=(X-1)*(S*(A-B)) := by
  calc
    (Y*A+B)-(A+Y*B)=(Y-1)*(A-B) := by
      simp only [Int.sub_mul, Int.mul_sub, Int.one_mul]
      omega
    _=(X-1)*(S*(A-B)) := by rw [hY, Int.mul_assoc]

/-- Signed carries for addition of 11 times a bounded signed digit tape. -/
theorem signed_carry_bound (x s c : Int)
    (hx : 0≤x ∧ x≤9) (hs : -9≤s ∧ s≤9) (hc : -11≤c ∧ c≤11) :
    -11≤(x+11*s+c)/10 ∧ (x+11*s+c)/10≤11 := by omega

def excluded (J d : Nat) := 506*J*10^d

theorem guard_count (J d : Nat) (hc : 506*J<10^(2+d)) :
    excluded J d<10^(2+2*d) := by
  have hp : 0<10^d := Nat.pow_pos (by decide)
  have h := Nat.mul_lt_mul_of_pos_right hc hp
  rw [show 2+2*d=(2+d)+d by omega, Nat.pow_add]
  exact h

theorem prefix_child (k a b c d e f g h i j : Nat)
    (hs : a+b+c+d+e+f+g+h+i+j<10*k) :
    a<k ∨ b<k ∨ c<k ∨ d<k ∨ e<k ∨ f<k ∨
    g<k ∨ h<k ∨ i<k ∨ j<k := by omega

theorem quotient_caps :
    (10000000-1892658 : Nat)=8107342 ∧
    (11*8107342 : Nat)%10000000=9180762 ∧
    9418200≤11*856208 ∧ 11*(856208+1)≤9418300 := by decide

/-- Exact linear response for the strict common-carry sector. The
first and last coefficients are padded by zero, not physical digits. -/
def grow (last : Int) : List Int → List Int
  | [] => [last]
  | x::xs => (x+last)::grow x xs

def flat (xs : List Int) : List Int := xs.map (fun x => 2*x)

theorem grow_mass (last : Int) (xs : List Int) :
    (grow last xs).sum=last+2*xs.sum := by
  induction xs generalizing last with
  | nil => simp [grow]
  | cons x xs ih => simp only [grow, List.sum_cons, ih]; omega

theorem grow_length (last : Int) (xs : List Int) :
    (grow last xs).length=xs.length+1 := by
  induction xs generalizing last with
  | nil => rfl
  | cons x xs ih => simp only [grow, List.length_cons, ih]; omega

theorem flat_mass (xs : List Int) : (flat xs).sum=2*xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [flat, List.map_cons, List.sum_cons] at *; omega

theorem flat_length (xs : List Int) : (flat xs).length=xs.length := by
  simp [flat]

theorem sum_bound (xs : List Int) (h : ∀ x, x∈xs → x≤18) :
    xs.sum≤18*(xs.length : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x≤18 := h x (by simp)
    have ht : ∀ y, y∈xs → y≤18 := fun y hy => h y (by simp [hy])
    have hi := ih ht
    simp only [List.sum_cons, List.length_cons] at *
    omega

theorem eight_clock_saturation (xs : List Int) (hlen : xs.length≤9)
    (hmass : xs.sum=256) (hb : ∀ x, x∈xs → x≤18) : False := by
  have h := sum_bound xs hb
  omega

#print axioms join_chart
#print axioms grow_join
#print axioms flat_join
#print axioms source_digit_capacity
#print axioms plus_generator
#print axioms anti_transfer
#print axioms signed_carry_bound
#print axioms guard_count
#print axioms prefix_child
#print axioms quotient_caps
#print axioms grow_mass
#print axioms grow_length
#print axioms flat_mass
#print axioms flat_length
#print axioms sum_bound
#print axioms eight_clock_saturation
end ForwardSkewRank
