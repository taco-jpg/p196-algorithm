import Std

/-! Exact local algebra for rank-bearing same-next aliases of the
ninth-clock growth quotient. The original-width embedding and residue
cycling theorem are supplied by the companion proof. -/
namespace NinthClockAliasRank
set_option autoImplicit false

/-- Both actual 11D adjacent sums at the fixed C/C join are 16.
The reflected incoming bit is one, so the raw pair has capacity. -/
theorem join_raw (incoming : Int) (h : 0≤incoming ∧ incoming≤1) :
    (16+incoming-10)+(16+1-10)=13 ∨
    (16+incoming-10)+(16+1-10)=14 := by
  omega

/-- Explicit midpoint split; every integer displacement in [-2,2]
is a legal digit split of either q=13 or q=14. -/
theorem midpoint_capacity (q x y : Int)
    (h : (q=13 ∧ x=6 ∧ y=7) ∨ (q=14 ∧ x=7 ∧ y=7))
    (t : Int) (ht : -2≤t ∧ t≤2) :
    0≤x+t ∧ x+t≤9 ∧ 0≤y-t ∧ y-t≤9 ∧ (x+t)+(y-t)=q := by
  omega

theorem safe_odd_outer (x y : Int) (h : x+y=17) : x≠y := by
  omega

/-- The exact change in integer value at a pair while keeping its
reflected raw digit sum fixed. -/
theorem pair_increment (x y t a b : Int) :
    (x+t)*a+(y-t)*b-(x*a+y*b)=t*(a-b) := by
  simp only [Int.add_mul, Int.sub_mul, Int.mul_sub]
  omega

/-- Abstract modular generator with exact witnesses of the cyclic
power relation. This represents the identity
F_(j+1)-10 F_j = 99 * 10^(a-j-1) modulo Q. -/
theorem generator (Q a b c d k l : Int)
    (hb : b=10*a+Q*k) (hc : c=10*d+Q*l) :
    (b-d)-10*(a-c)=99*d+Q*(k+10*l) := by
  calc
    (b-d)-10*(a-c) = (b-10*a)+10*(c-10*d)+99*d := by omega
    _ = Q*k+10*(Q*l)+99*d := by rw [hb,hc]; omega
    _ = 99*d+Q*(k+10*l) := by
      simp [Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm,
        Int.add_assoc, Int.add_left_comm, Int.add_comm]

theorem coefficient_bounds (a b : Int)
    (ha : 0≤a ∧ a≤9) (hb : 0≤b ∧ b≤9) :
    -90≤a-10*b ∧ a-10*b≤9 := by
  omega

/-- Any integer in [-2n,2n] is a sum of n legal pair displacements.
No search or uncontrolled borrow is needed. -/
theorem distribute (n : Nat) (u : Int)
    (hu : -2*(n:Int)≤u ∧ u≤2*(n:Int)) :
    ∃ xs : List Int, xs.length=n ∧
      (∀ v, v∈xs → -2≤v ∧ v≤2) ∧ xs.sum=u := by
  induction n generalizing u with
  | zero =>
    have hzero : u=0 := by omega
    subst u
    exact ⟨[], by simp, by simp, by simp⟩
  | succ n ih =>
    let z : Int :=
      if u>2*(n:Int) then u-2*(n:Int)
      else if u< -2*(n:Int) then u+2*(n:Int) else 0
    have hz : -2≤z ∧ z≤2 := by
      dsimp [z]
      split
      · omega
      · split <;> omega
    have hr : -2*(n:Int)≤u-z ∧ u-z≤2*(n:Int) := by
      dsimp [z]
      split
      · omega
      · split <;> omega
    obtain ⟨xs, hlen, hall, hsum⟩ := ih (u-z) hr
    refine ⟨z::xs, by simp [hlen], ?_, ?_⟩
    · intro v hv
      simp only [List.mem_cons] at hv
      rcases hv with hv | hv
      · subst v
        exact hz
      · exact hall v hv
    · simp only [List.sum_cons,hsum]
      omega

theorem fortyfive (u : Int) (hu : -90≤u ∧ u≤9) :
    ∃ xs : List Int, xs.length=45 ∧
      (∀ v, v∈xs → -2≤v ∧ v≤2) ∧ xs.sum=u := by
  exact distribute 45 u (by omega)

/-- The prescribed block has length <=75+7m. For m>=4 its existing
copy count >=10^m-1 already supplies 45(L+1) internal joins. -/
theorem exponential_stock (n : Nat) :
    45*(76+7*(n+4))+2≤10^(n+4) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+4=n+4+1 by omega, Nat.pow_succ]
    omega

theorem larger_rank_stock (m L N : Nat)
    (hm : 4≤m) (hL : L≤75+7*m) (hN : 10^m-1≤N) :
    45*(L+1)≤N-1 := by
  have h := exponential_stock (m-4)
  have hm' : m-4+4=m := by omega
  rw [hm'] at h
  omega

theorem m3_stock : 45*5≤999-1 ∧ Nat.gcd 78 5=1 := by
  decide

theorem join_raw_tail :
    (14+1-10 : Int)+(14+1-10)=10 ∧
    (7+1 : Int)+(16+1-10)=15 ∧
    (8 : Int)+(17+1-10)=16 ∧
    (10-10 : Int)+(10-10)=0 ∧ (3+1 : Int)+(3+1)=8 ∧
    (15-9 : Int)+(16-9)=13 := by
  decide

/-- A literal lag-one palindromic source would have its first five
padded digits determined by the first five M10 raw coefficients. -/
theorem no_lag_one_pal (p0 p1 p2 p3 p4 : Int)
    (h0 : p0=8) (h1 : p0+p1=13) (h2 : p1+p2=11)
    (h3 : p2+p3=8) (h4 : p3+p4=1) (hp : 0≤p4) : False := by
  omega

#print axioms join_raw
#print axioms midpoint_capacity
#print axioms safe_odd_outer
#print axioms pair_increment
#print axioms generator
#print axioms coefficient_bounds
#print axioms distribute
#print axioms fortyfive
#print axioms exponential_stock
#print axioms larger_rank_stock
#print axioms m3_stock
#print axioms join_raw_tail
#print axioms no_lag_one_pal
end NinthClockAliasRank
