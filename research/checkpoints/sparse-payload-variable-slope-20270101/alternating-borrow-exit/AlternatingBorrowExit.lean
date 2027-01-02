import Std

namespace Fusion196.AlternatingBorrowExit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0

/-- Padded two-digit reversal; used for base-100 tiles. -/
def rev2 (x : Int) : Int := 10*(x%10)+x/10

theorem tile_reversals (j : Int) (hj : 0≤j ∧ j≤8) :
    rev2 (90-10*j)=9-j ∧
    rev2 (90+j)=10*j+9 ∧
    rev2 (18+9*j)=81-9*j ∧
    rev2 (18-j)=81-10*j ∧
    rev2 (9+10*j)=90+j ∧
    rev2 89=98 ∧ rev2 90=9 ∧ rev2 18=81 := by
  unfold rev2
  omega

theorem tile_bounds (j : Int) (hj : 0≤j ∧ j≤8) :
    0≤90-10*j ∧ 90-10*j<100 ∧
    0≤90+j ∧ 90+j<100 ∧
    0≤18+9*j ∧ 18+9*j<100 ∧
    0≤18-j ∧ 18-j<100 ∧
    0≤9+10*j ∧ 9+10*j<100 := by omega

def U (S X j : Int) := 9*S+1+10*j-j*X
def B (S X j : Int) := 90*S-1+100*j-10*j*X
def C (S X j : Int) := 18*S-9-90*j+9*j*X
def D (S X j : Int) := 90*S-10*j+j*X

theorem caps_relation (Q S X j : Int) (hQ:Q=99*S+1) :
    B S X j=10*U S X j-11 ∧
    C S X j=Q-9*U S X j-1 ∧
    D S X j=Q-U S X j := by
  simp only [B,C,D,U,hQ,Int.mul_add,Int.mul_sub,Int.mul_assoc]
  omega

/-- Numeric identity of the actual top10 and three width-e blocks. -/
theorem T_blocks (Q u : Int) :
    (Q-1)*((10*Q+1)*(Q+u)-Q)=
      10*Q*Q*Q+(10*u-11)*Q*Q+(Q-9*u-1)*Q+(Q-u) := by
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,
    Int.one_mul,Int.mul_one]
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  have h1 : Q*(Q*11)=11*(Q*Q) := by ac_rfl
  have h2 : Q*(Q*10)=10*(Q*Q) := by ac_rfl
  have h3 : Q*(u*9)=9*(Q*u) := by ac_rfl
  have h4 : Q*(u*10)=10*(Q*u) := by ac_rfl
  rw [h1,h2,h3,h4]
  omega

-- X=100^(r-1), Y=100^(r-2), and S=1+100+...+100^(r-1).
-- Three distinct modified tile positions for r>=3.
def Br (S X Y j : Int) := 9*S+89*X+10*j*Y-j
def Cr (S X Y j : Int) := 81*S+(9+j)*X-10*j*Y-9*j
def Dr (S X j : Int) := 9*S-j*X+10*j

theorem reversal_sum (S X Y j : Int) :
    Br S X Y j+Cr S X Y j+Dr S X j=99*S+98*X := by
  simp only [Br,Cr,Dr,Int.add_mul]
  omega

/-- Reversing true top10 and three padded blocks shifts the reversed blocks
    by two digits. Its residue is computed exactly, not inferred from a scan. -/
theorem reverse_reduce (Q b c d : Int) :
    100*Q*Q*d+100*Q*c+100*b+1 =
    100*(b+c+d)+1+(Q-1)*(100*((Q+1)*d+c)) := by
  simp only [Int.sub_mul,Int.mul_add,Int.add_mul,Int.one_mul,Int.mul_one]
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

theorem reverse_charge (Q S X Y j : Int) (hQ : Q=99*S+1) (hX:Q=100*X) :
    100*Q*Q*Dr S X j+100*Q*Cr S X Y j+100*Br S X Y j+1 =
      99+(Q-1)*(198+100*((Q+1)*Dr S X j+Cr S X Y j)) := by
  rw [reverse_reduce,reversal_sum]
  have h : 100*(99*S+98*X)+1=99+(Q-1)*198 := by
    simp only [Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.one_mul]
    omega
  -- grouped expansion is independent of the particular digits
  have he : (Q-1)*(198+100*((Q+1)*Dr S X j+Cr S X Y j)) =
      (Q-1)*198+(Q-1)*(100*((Q+1)*Dr S X j+Cr S X Y j)) :=
    Int.mul_add _ _ _
  rw [he]
  omega

/-- Since 99 divides the old even-rank modulus, the precise gcd is 99. -/
theorem rank_gcd (R k z : Nat) (h : 99∣R) :
    Nat.gcd (k*R+(99+z*R)) R=99 := by
  rw [Nat.gcd_comm]
  have he : k*R+(99+z*R)=99+(k+z)*R := by
    rw [Nat.add_mul]
    ac_rfl
  rw [he,Nat.gcd_add_mul_right_right,Nat.gcd_eq_right h]

/-- An actual ordinary folded pair at source index e has units9 from C
    and tens8 from the low tile of B. This guarantees a carry in the
    flat original step, hence its output is nonpalindromic. -/
theorem raw17 (j : Int) (_hj : 0≤j ∧ j≤8) :
    (9+10*j)%10+89/10=17 := by omega

def revBlock : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => (x%10)*10^n+revBlock n (x/10)

/-- r=2 is the overlapping-position exception, not part of the theorem. -/
theorem width4_exception :
    revBlock 14 10188982899810 = 1899828988101 ∧
    10188982899810+revBlock 14 10188982899810=12088811887911 ∧
    10188982899810%9999=0 ∧
    1899828988101%9999=0 ∧
    12088811887911%9999=0 := by decide

#print axioms tile_reversals
#print axioms tile_bounds
#print axioms caps_relation
#print axioms T_blocks
#print axioms reversal_sum
#print axioms reverse_reduce
#print axioms reverse_charge
#print axioms rank_gcd
#print axioms raw17
#print axioms width4_exception
end Fusion196.AlternatingBorrowExit
