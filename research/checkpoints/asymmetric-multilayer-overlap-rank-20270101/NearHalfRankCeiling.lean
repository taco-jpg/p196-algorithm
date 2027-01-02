import Std
set_option autoImplicit false
namespace NearHalfRankCeiling
/-- Cyclic carry equation for a folded residue column, with carry bound
    from the maximal column value. The full-word adapter is in the paper. -/
theorem carry_bound (t c prev M : Int) (ht : t ≤ 27)
    (he : t + prev = 10*c) (hmax : c=M) (hp : prev≤M) :
    M≤3 := by omega

theorem column_min (t c prev : Int) (hc : 1≤c) (hp : prev≤3)
    (he : t + prev=10*c) : 7≤t := by omega

theorem max26 (t c prev M : Int) (ht : t≤26)
    (he : t+prev=10*c) (hmax : c=M) (hp : prev≤M) :
    M≤2 := by omega

theorem fixed26 (c prev : Int) (hprev : 1≤prev ∧ prev≤2)
    (he : 26+prev=10*c) : False := by omega

/-- For the central forced column at rank r+1. -/
theorem singleton9 (c prev : Int) (_hc : 1≤c) (hp : 1≤prev ∧ prev≤2)
    (he : 9+prev=10*c) : c=1 ∧ prev=1 := by omega

theorem paired24 (a b c d prev : Int)
    (ha : a≤18) (hc : 1≤c) (hd : d=1)
    (hp : 1≤prev) (he : a+1=10*c) (hf : b+prev=10*d)
    (hs : a+b=24) : False := by omega

theorem central7 (a b c d p q : Int) (hc : 1≤c) (hd : 1≤d)
    (hp : p≤2) (hq : q≤2)
    (he : a+p=10*c) (hf : b+q=10*d)
    (hs : a+b=7) : False := by omega

/-- For r-k, k=1,2,3 the fixed residue is incompatible with any
    positive cyclic carry bounded by 3. -/
theorem fixed_near (q c prev : Int)
    (hq : q=5 ∨ q=6 ∨ q=11)
    (hp : 1≤prev ∧ prev≤3) (he : q+9+prev=10*c) : False := by
  omega

theorem paired8 (a b c d p q : Int) (hc : 1≤c) (hd : 1≤d)
    (hp : p≤3) (hq : q≤3)
    (he : a+p=10*c) (hf : b+q=10*d)
    (hs : a+b=8) : False := by omega

/-- D center and exterior multiplication data in the actual C/c and
    CB geometry; lists are local exact digit blocks, not arbitrary words. -/
theorem local_digits :
    (2+1 : Int)=3 ∧ (1+9 : Int)=10 ∧ (9+4 : Int)=13 ∧
    (4+4 : Int)=8 ∧ 10%10=0 ∧ 11%10=1 ∧ 14%10=4 ∧
    13%10=3 ∧ 9%10=9 ∧
    (8+9 : Int)=17 ∧ (2+3 : Int)=5 ∧ (3+3 : Int)=6 ∧
    (6+5 : Int)=11 ∧ (0+9 : Int)=9 ∧ (4+4 : Int)=8 ∧
    (0+1 : Int)=1 := by decide

theorem mirror_delta (a b p q : Int) (hp : -1≤p ∧ p≤1)
    (hq : -1≤q ∧ q≤1) (he : 10*(a-b)=p-q) :
    a=b ∧ p=q := by omega

/-- Integer scaled bound when a lead-one positive factor loses one digit.
    A is ten times the old leading-width power. -/
theorem drop_top9 (n A : Int) (_hA : 0<A)
    (hl : 10*n≥9*A) (hh : n<A) :
    9*A≤10*n ∧ 10*n<10*A := by omega

/-- Generic exact polynomial pulse after replacing x^s by Q. -/
theorem paired_pulse (a b X R : Int) (h : X-1=R) :
    X*a-b-a+X*b=R*(a+b) := by
  subst R
  rw [Int.sub_mul, Int.mul_add, Int.one_mul]
  omega

#print axioms paired_pulse
#print axioms mirror_delta
#print axioms drop_top9
#print axioms carry_bound
#print axioms column_min
#print axioms max26
#print axioms fixed26
#print axioms singleton9
#print axioms paired24
#print axioms central7
#print axioms fixed_near
#print axioms paired8
#print axioms local_digits
end NearHalfRankCeiling
