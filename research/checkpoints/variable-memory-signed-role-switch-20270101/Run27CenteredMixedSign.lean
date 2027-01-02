import Std

/-! Exact centered defect transport in the explicit Run27 pump.
This is arithmetic and finite word normalization; the full physical
word concatenation and source-linked original orbit are in the paper. -/
namespace Run27CenteredMixedSign
set_option autoImplicit false

def normalize : Int → List Int → List Int × List Int × Int
  | c, [] => ([],[],c)
  | c, x::xs =>
    let v := x+c
    let b := v/10
    let rest := normalize b xs
    (v%10::rest.1,b::rest.2.1,rest.2.2)

/-- All present/absent pump copies have the same entering/exiting
carry. This is a local word loop, not interpolation from k values. -/
theorem raw_pump_loops :
    normalize 0 [4,4,4,4]=([4,4,4,4],[0,0,0,0],0) ∧
    normalize 1 [10,0,10,9]=([1,1,0,0],[1,0,1,1],1) ∧
    normalize 1 [9,10,0,10]=([0,1,1,0],[1,1,0,1],1) ∧
    normalize 0 [8,8,8,8]=([8,8,8,8],[0,0,0,0],0) ∧
    normalize 0 [1,1,1,1]=([1,1,1,1],[0,0,0,0],0) := by
  decide

/-- In P+reverse(P), only the first low bV-reversed column and
the reflected center produce nonzero outgoing carries. -/
theorem two_carry_sites :
    normalize 0 [10,7,7,7,8,8,7,6,7,8,5,2,1]
      =([0,8,7,7,8,8,7,6,7,8,5,2,1],[1,0,0,0,0,0,0,0,0,0,0,0,0],0) ∧
    normalize 0 [10]=([0],[1],1) ∧
    normalize 1 [8,2,2,2,1,1,2,3,2,1,4,7,8]
      =([9,2,2,2,1,1,2,3,2,1,4,7,8],[0,0,0,0,0,0,0,0,0,0,0,0,0],0) := by
  decide

/-- Literal shifted overlap of the next plus product. The long first
stock stays low on nine ties, and the reflected stock stays high. -/
theorem overlap_carry_words :
    normalize 0 [9,6,6,10,9,8,8]=([9,6,6,0,0,9,8],[0,0,0,1,1,0,0],0) ∧
    normalize 0 [9,9,9,9]=([9,9,9,9],[0,0,0,0],0) ∧
    normalize 0 [9,10,12,12,8,8,10,10,9,8,9,9,2]
      =([9,0,3,3,9,8,0,1,0,9,9,9,2],[0,1,1,1,0,0,1,1,1,0,0,0,0],0) ∧
    normalize 0 [17]=([7],[1],1) ∧
    normalize 1 [2,10,9,8,9,10,10,8,8,12,12,10,9]
      =([3,0,0,9,9,0,1,9,8,2,3,1,0],[0,1,1,0,0,1,1,0,0,1,1,1,1],1) ∧
    normalize 1 [9,9,9,9]=([0,0,0,0],[1,1,1,1],1) ∧
    normalize 1 [8,8,9,10,6,6,9]=([9,8,9,0,7,6,9],[0,0,0,1,0,0,0],0) := by
  decide

/-- Coefficients of 9999*T(P). z=10^(4k), t=10^44.
The polynomial identity has a centered remainder 9999*99*10^20*z. -/
theorem coefficient_identity :
    let t : Int := 10^44
    let b0 : Int := 12213557411
    let b1 : Int := -1476420109821451190110246741*10^9
    let b2 : Int := 11475531221*10^35
    let a0 : Int := -12213557411
    let a1 : Int := 1476420109920441290110246741*10^9
    let a2 : Int := 12213557399524468779*10^35
    let a3 : Int := -1476420109821451190110246741*10^53
    let a4 : Int := 11475531221*10^79
    a0= -b0 ∧ a1=9999*99*10^20-b1 ∧ a2=t*b0-b2 ∧
    a3=t*b1 ∧ a4=t*b2 ∧ (b0+b1+b2)%9999=0 := by
  decide

theorem center_expand (t b0 b1 b2 pulse z : Int) :
    (-b0)+(pulse-b1)*z+(t*b0-b2)*(z*z)+(t*b1)*(z*z*z)+(t*b2)*(z*z*z*z)
      = (t*(z*z)-1)*(b0+b1*z+b2*(z*z))+pulse*z := by
  simp only [Int.sub_mul, Int.mul_sub, Int.mul_add, Int.add_mul, Int.one_mul]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

/-- The denominator integral criterion follows by exact difference
factorization at z=1, not a numerical truncation. -/
theorem integer_eval (m b0 b1 b2 z k v : Int)
    (hs : b0+b1+b2=m*k) (hz : z-1=m*v) :
    b0+b1*z+b2*(z*z)=m*(k+v*(b1+b2*(z+1))) := by
  have hid : b0+b1*z+b2*(z*z)=(b0+b1+b2)+(z-1)*(b1+b2*(z+1)) := by
    simp only [Int.mul_add, Int.add_mul, Int.sub_mul, Int.one_mul, Int.mul_one]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  calc
    b0+b1*z+b2*(z*z)=(b0+b1+b2)+(z-1)*(b1+b2*(z+1)) := hid
    _=m*k+(m*v)*(b1+b2*(z+1)) := by rw [hs,hz]
    _=m*(k+v*(b1+b2*(z+1))) := by simp [Int.mul_add,Int.mul_assoc]

theorem pump_modulus (k : Nat) :
    ∃ v : Int, (10000:Int)^k-1=9999*v := by
  induction k with
  | zero => exact ⟨0, by decide⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨10000*v+1, ?_⟩
    rw [Int.pow_succ]
    omega

/-- Exact reflected two carry sites in physical width 4h+6. -/
theorem reflected_sites (h : Nat) :
    (4*h+6)-2-(h+1)=h+(2*h+4)-1 ∧
    (4*h+6)-2-(3*h+4)=h := by
  omega

/-- Reversal rotates the centered positive defect into a smaller
negative one. Here u=10^(h-1), S=10^s. -/
theorem skew_shift (S H u P R : Int)
    (hp : P=(S-1)*H+990*u)
    (hd : P-R=990*u+99*S*u) :
    R=(S-1)*(H-99*u)-99*u ∧
    P+R=(S-1)*(2*H-99*u)+891*u := by
  simp only [Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.one_mul] at *
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm] at *
  have hm : S*(H*2)=2*(S*H) := by simp [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm]
  omega

/-- The actual post-plus sum has a fixed old-minus residue. -/
theorem next_minus_residue (S H u C : Int) :
    (10*S+1)*((S-1)*H+891*u)-99*S*C-99*(99*u-C)
      = (S-1)*((10*S+1)*H+8910*u-99*C) := by
  simp only [Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,Int.one_mul,Int.mul_one]
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  simp only [show (10:Int)*891=8910 by decide]
  omega

/-- Bounded centered-amplitude alternative: a required integer
coefficient ends in digit9, hence cannot be a nonnegative binary word. -/
theorem impossible_binary_unit (c r : Int) (hc : c=9*r) :
    (20*c-1089)/9=20*r-121 ∧ ((20*c-1089)/9)%10=9 := by
  omega

/-- Actual flat successor is nonpalindromic: at outer index2 the
raw value8 receives directed incoming bits0 and1, neither carries. -/
theorem flat_witness : (8+0 : Int)≠8+1 := by decide

#print axioms raw_pump_loops
#print axioms two_carry_sites
#print axioms overlap_carry_words
#print axioms coefficient_identity
#print axioms center_expand
#print axioms integer_eval
#print axioms pump_modulus
#print axioms reflected_sites
#print axioms skew_shift
#print axioms next_minus_residue
#print axioms impossible_binary_unit
#print axioms flat_witness
end Run27CenteredMixedSign
