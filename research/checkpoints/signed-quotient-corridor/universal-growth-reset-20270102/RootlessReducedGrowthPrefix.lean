import Std
namespace RootlessReducedGrowthPrefix
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

def bit (v : Int) : Prop := 0≤v ∧ v≤1
def carry (q l u : Int) : Prop := 0≤q+l-10*u ∧ q+l-10*u≤9

/-- The equal outer reduced digit r at genuine growth port01 forces
old raw r+9 and low outgoing carry1. -/
theorem outer_matched_growth (r L : Int)
    (hm : r=r+9-9*L) : L=1 := by omega

/-- Equal next reduced nine, with incoming low carry1, forces the
opposite high bit1 and raw18. This is the exact local inverse equation. -/
theorem next_matched_nine (h L : Int)
    (hh : bit h) (_hL : bit L)
    (hm : 9=9+9*h-9*L)
    (hc : carry (9+9*h) 1 L) :
    h=1 ∧ L=1 ∧ 9+9*h=18 := by
  unfold bit at hh _hL
  unfold carry at hc
  omega

/-- A real growing reverse-add output has leading1, hence its folded
outer pair cannot exceed10. -/
theorem growing_output_head_bound (u : Int)
    (hu : 0≤u ∧ u≤9) : 1+u≤10 := by omega

/-- In a flat step, the outer high carry is zero and the low input
carry zero. An odd emitted outer raw pair forces inner port01. -/
theorem flat_odd_head_port (q L H : Int)
    (hq : 0≤q ∧ q≤18) (hL : bit L) (hH : bit H)
    (hl : carry q 0 L) (hh : carry q H 0)
    (ho : (2*q+H-10*L)%2=1) : L=0 ∧ H=1 := by
  unfold bit at hL hH
  unfold carry at hl hh
  omega

/-- Every ordinary flat column entered at port01 emits at most17.
The old tie9 emits9; a strict high raw column emits at most17. -/
theorem flat_port01_bound (q L H : Int)
    (hq : 0≤q ∧ q≤18) (_hL : bit L) (hH : bit H)
    (hl : carry q 0 L) (hh : carry q H 1) :
    2*q+H-10*(L+1)≤17 := by
  unfold bit at _hL hH
  unfold carry at hl hh
  omega

/-- No original flat predecessor can emit outer pair r+9 and next18
when r is an even decimal digit in 2..8. All actual carry bits are
retained at the two ordinary paired columns. -/
theorem no_flat_predecessor (r q0 q1 L1 H1 L2 H2 : Int)
    (hr : 2≤r ∧ r≤8 ∧ r%2=0)
    (hq0 : 0≤q0 ∧ q0≤18) (hq1 : 0≤q1 ∧ q1≤18)
    (hL1 : bit L1) (hH1 : bit H1) (hL2 : bit L2) (hH2 : bit H2)
    (hl0 : carry q0 0 L1) (hh0 : carry q0 H1 0)
    (hl1 : carry q1 L1 L2) (hh1 : carry q1 H2 H1)
    (ho0 : 2*q0+H1-10*L1=r+9)
    (ho1 : 2*q1+L1+H2-10*(L2+H1)=18) : False := by
  have hp := flat_odd_head_port q0 L1 H1 hq0 hL1 hH1 hl0 hh0 (by omega)
  obtain ⟨h0,h1⟩ := hp
  rw [h0] at hl1
  rw [h1] at hh1
  have hb := flat_port01_bound q1 L2 H2 hq1 hL2 hH2 hl1 hh1
  omega

/-- No original genuine growing predecessor can emit the same outer pair. -/
theorem no_growing_predecessor (r u : Int)
    (hr : 2≤r ∧ r≤8) (hu : 0≤u ∧ u≤9)
    (ho : 1+u=r+9) : False := by
  have hb := growing_output_head_bound u hu
  omega

/-- Full symmetric old raw tape of the explicit target family. -/
def raw (M r i : Nat) : Nat :=
  if i=0 ∨ i+1=M then 9+r else 18
def oldCarry (i : Nat) : Nat := if i=0 then 0 else 1
def red (M r i : Nat) : Nat := raw M r i-9*oldCarry (M-i)

theorem family_raw_symmetric (M r i : Nat)
    (hi : i<M) : raw M r i=raw M r (M-1-i) := by
  unfold raw
  by_cases h : i=0 ∨ i+1=M
  · have h' : M-1-i=0 ∨ M-1-i+1=M := by omega
    simp [h,h']
  · have h' : ¬(M-1-i=0 ∨ M-1-i+1=M) := by omega
    simp [h,h']

theorem family_actual_carry (M r i : Nat)
    (hr : 2≤r ∧ r≤8) (_hi : i<M) :
    (raw M r i+oldCarry i)/10=oldCarry (i+1) := by
  unfold raw oldCarry
  simp only [show i+1≠0 by omega, if_false]
  split <;> split <;> omega

theorem family_terminal_growth (M : Nat) (hm : 4≤M) :
    oldCarry 0=0 ∧ oldCarry M=1 := by
  simp [oldCarry,show M≠0 by omega]

theorem family_reduced (M r i : Nat)
    (hi : i<M) :
    red M r i=(if i=0 ∨ i+1=M then r else 9) := by
  have h : M-i≠0 := by omega
  unfold red raw oldCarry
  simp [h]
  split <;> omega

/-- At an actual odd center M/2, the symmetric raw is18, hence
represents the genuine old center digit9 and reduced odd center9. -/
theorem family_odd_center (M r : Nat)
    (hm : 4≤M) (_hodd : M%2=1) :
    raw M r (M/2)=18 ∧ red M r (M/2)=9 := by
  have hi : M/2<M := by omega
  have h0 : M/2≠0 := by omega
  have h1 : M/2+1≠M := by omega
  constructor
  · simp [raw,h0,h1]
  · rw [family_reduced M r (M/2) hi]
    simp [h0,h1]

/-- Exact polynomial identities once the displayed physical decimal
blocks have been normalized; the paper verifies those blocks. -/
theorem family_numeric (P r : Int) :
    (10*P-(10-r))+((r+1)*P-1)=(r+11)*P+r-11 ∧
    ((r+11)*P+r-11)+(10*r*P+10*r-99)=11*((r+1)*P+r-10) := by
  constructor
  · simp only [Int.add_mul, Int.one_mul]
    omega
  · simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.mul_assoc, Int.one_mul]
    omega

#print axioms outer_matched_growth
#print axioms next_matched_nine
#print axioms growing_output_head_bound
#print axioms flat_odd_head_port
#print axioms flat_port01_bound
#print axioms no_flat_predecessor
#print axioms no_growing_predecessor
#print axioms family_raw_symmetric
#print axioms family_actual_carry
#print axioms family_terminal_growth
#print axioms family_reduced
#print axioms family_odd_center
#print axioms family_numeric
end RootlessReducedGrowthPrefix
