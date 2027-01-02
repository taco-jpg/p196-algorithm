import Std

/-! Local arithmetic of the post-M10 genuinely skew minus quotient
cap and the even-width rank correction. Full physical word and residue
cycling are proved in the companion paper. -/
namespace TenthClockSkewRank
set_option autoImplicit false

/-- An outgoing borrow in an isolated upper quotient digit can only
make a physical digit at least9. -/
theorem upper_borrow_digit (p a b n : Int)
    (hp : 0≤p ∧ p≤9) (ha : 0≤a ∧ a≤1) (hb : 0≤b ∧ b≤1)
    (hn : n=p-a+10*b) (hsmall : n<9) : b=0 := by
  omega

theorem upper_clear (p b n : Int)
    (hp : 0≤p ∧ p≤9) (hb : 0≤b ∧ b≤1)
    (hn : n=p+10*b) (hd : 0≤n ∧ n≤9) :
    b=0 ∧ n=p := by
  omega

theorem low_borrow_persists (p b n : Int)
    (hp : 0≤p ∧ p≤9) (hb : 0≤b ∧ b≤1)
    (hn : n= -p-1+10*b) (hd : 0≤n ∧ n≤9) :
    b=1 ∧ n=9-p := by
  omega

theorem low_borrow_starts (p b n : Int)
    (hp : 1≤p ∧ p≤9) (hb : 0≤b ∧ b≤1)
    (hn : n= -p+10*b) (hd : 0≤n ∧ n≤9) :
    b=1 ∧ n=10-p := by
  omega

/-- For the actual exterior, q4=1 prevents any upper borrow before
position4. Constant reflected quotient sum would need opposite parity
at q0 and q3 when P has nonzero units. -/
theorem no_constant_pairs_nonzero_units (a p a3 p3 k : Int)
    (h0 : a+10-p=8) (h3 : a3+9-p3=8)
    (h01 : a+p=k) (h31 : a3+p3=k) : False := by
  omega

/-- With P units zero, q1=13 forces a positive next low quotient
digit, then its first borrow makes q1 even if the pair sum is constant. -/
theorem no_constant_pairs_zero_units (a a1 p1 k : Int)
    (h0 : a=8) (h1 : a1+10-p1=13)
    (h01 : a=k) (h11 : a1+p1=k) : False := by
  omega

/-- Explicit literal splits of the true exterior; the quotient low
block is the complement of the prescribed seven-digit n suffix. -/
theorem cap_arithmetic :
    (1+7 : Int)=8 ∧ (6+7 : Int)=13 ∧ (5+6 : Int)=11 ∧
    (4+4 : Int)=8 ∧ (0+1 : Int)=1 ∧ (9+9 : Int)=18 ∧
    (0+9 : Int)=9 ∧ (10000000-9914677 : Int)=85323 ∧
    (1654090+1 : Int)/10=165409 := by
  decide

theorem cap_pair_sums :
    (3+1 : Int)=4 ∧ (2+6 : Int)=8 ∧ (3+5 : Int)=8 ∧
    (5+4 : Int)=9 ∧ (8+0 : Int)=8 ∧ (0+9 : Int)=9 := by
  decide

/-- Special phase whose reflected residue is the adjacent phase:
the coefficient is -9*10^j and hence +/-2 modulo11. -/
theorem adjacent_phase (a : Int) : a-10*a= -9*a := by omega

theorem centered_mod11_pos (n : Int) :
    ∃ t : Int, -5≤t ∧ t≤5 ∧ (n+2*t)%11=0 := by
  let r : Int := (-6*n)%11
  let t : Int := if r>5 then r-11 else r
  have hr : 0≤r ∧ r<11 := by
    dsimp [r]
    omega
  have hq := Int.emod_add_ediv (-6*n) 11
  have hfit : n+2*r=11*(-n-2*((-6*n)/11)) := by
    dsimp [r]
    omega
  refine ⟨t, ?_, ?_⟩
  · dsimp [t]
    split <;> omega
  · dsimp [t]
    split <;> omega

theorem centered_mod11_neg (n : Int) :
    ∃ t : Int, -5≤t ∧ t≤5 ∧ (n-2*t)%11=0 := by
  obtain ⟨t, h1, h2, h3⟩ := centered_mod11_pos n
  refine ⟨-t, by omega, by omega, by omega⟩

/-- Three midpoint pairs, each with +/-2 units, suffice for the
centered residue representative at the special phase. -/
theorem three_pairs (t : Int) (ht : -5≤t ∧ t≤5) :
    ∃ x y z : Int, -2≤x ∧ x≤2 ∧ -2≤y ∧ y≤2 ∧
      -2≤z ∧ z≤2 ∧ x+y+z=t := by
  by_cases h1 : t≤-3
  · exact ⟨-2,-2,t+4, by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  · by_cases h2 : t≥3
    · exact ⟨2,2,t-4, by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨t,0,0, by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem exponential_stock (n : Nat) :
    48*(76+7*(n+4))+2≤10^(n+4) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show n+1+4=n+4+1 by omega, Nat.pow_succ]
    omega

theorem larger_rank_stock (m L N : Nat)
    (hm : 4≤m) (hL : L≤75+7*m) (hN : 10^m-1≤N) :
    48*(L+1)≤N-1 := by
  have h := exponential_stock (m-4)
  have hm' : m-4+4=m := by omega
  rw [hm'] at h
  omega

theorem chosen_even_odd_diagnostics :
    Nat.gcd 81 8=1 ∧ 48*8≤999-1 ∧
    Nat.gcd 84 85=1 ∧ 48*85≤9999-1 := by
  decide

/-- The preceding q13 guard in q=[7,13,7] has both incoming carries0
and both outgoing1. The actual next flat raw there is6. -/
theorem shared_successor_marker : (2*13-20 : Int)=6 := by decide

#print axioms upper_borrow_digit
#print axioms upper_clear
#print axioms low_borrow_persists
#print axioms low_borrow_starts
#print axioms no_constant_pairs_nonzero_units
#print axioms no_constant_pairs_zero_units
#print axioms cap_arithmetic
#print axioms cap_pair_sums
#print axioms adjacent_phase
#print axioms centered_mod11_pos
#print axioms centered_mod11_neg
#print axioms three_pairs
#print axioms exponential_stock
#print axioms larger_rank_stock
#print axioms chosen_even_odd_diagnostics
#print axioms shared_successor_marker
end TenthClockSkewRank
