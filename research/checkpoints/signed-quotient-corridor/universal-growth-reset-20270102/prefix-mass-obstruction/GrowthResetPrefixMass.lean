import Std
namespace GrowthResetPrefixMass
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

structure Port where
  l : Int
  h : Int

abbrev Pair := Int × Int

def bit (x : Int) : Prop := 0≤x ∧ x≤1
def digit (x : Int) : Prop := 0≤x ∧ x≤9
def goodPort (p : Port) : Prop := bit p.l ∧ bit p.h

/-- Exact old symmetric raw and both actual directed carry equations. -/
def Edge (s t : Port) (p : Pair) : Prop :=
  let q := p.1+9*s.h
  goodPort s ∧ goodPort t ∧ digit p.1 ∧ digit p.2 ∧
  0≤q ∧ q≤18 ∧ p.2=q-9*t.l ∧
  digit (q+s.l-10*t.l) ∧ digit (q+t.h-10*s.h)

inductive Path : Port → List Pair → Port → Prop where
  | nil (s : Port) : Path s [] s
  | cons {s t u : Port} {p : Pair} {ps : List Pair} :
    Edge s t p → Path t ps u → Path s (p::ps) u

theorem path_append {s t u : Port} {a b : List Pair}
    (h : Path s a t) (k : Path t b u) : Path s (a++b) u := by
  induction h with
  | nil => exact k
  | cons h _ ih => exact Path.cons h (ih k)

/-- From the genuine initial growing cut01, the matched r,9,d
prefix reaches every prescribed cut (L,H). The first r may be even. -/
theorem all_cut_prefix (r d L H : Int)
    (hr : 2≤r ∧ r≤8) (hd : 1≤d ∧ d≤8)
    (hL : bit L) (hH : bit H) :
    Path ⟨0,1⟩ [(r,r),(9,9),(d,d)] ⟨L,H⟩ := by
  have h1 : Edge ⟨0,1⟩ ⟨1,1⟩ (r,r) := by
    simp [Edge,goodPort,bit,digit] <;> omega
  have h2 : Edge ⟨1,1⟩ ⟨1,L⟩ (9,9) := by
    unfold bit at hL
    simp [Edge,goodPort,bit,digit] <;> omega
  have h3 : Edge ⟨1,L⟩ ⟨L,H⟩ (d,d) := by
    unfold bit at hL hH
    simp [Edge,goodPort,bit,digit] <;> omega
  exact Path.cons h1 (Path.cons h2 (Path.cons h3 (Path.nil ⟨L,H⟩)))

/-- Any real suffix path can keep its incoming cut and actual terminal. -/
theorem replacement_suffix (r d L H : Int) (tail : List Pair) (t : Port)
    (hr : 2≤r ∧ r≤8) (hd : 1≤d ∧ d≤8)
    (hL : bit L) (hH : bit H) (ht : Path ⟨L,H⟩ tail t) :
    Path ⟨0,1⟩ ([(r,r),(9,9),(d,d)]++tail) t :=
  path_append (all_cut_prefix r d L H hr hd hL hH) ht

/-- Odd width: reflected source digits share parity, so the alternating
raw prefix charge is r+d-9+9H. It covers all residues while r is even. -/
theorem odd_prefix_residue (R H : Int) (_hH : bit H) :
    ∃ r d : Int, (r=2 ∨ r=4 ∨ r=6 ∨ r=8) ∧
      1≤d ∧ d≤8 ∧ (r+d-9+9*H)%11=R%11 := by
  let x := (R+9-9*H)%11
  let s := if x<3 then x+11 else x
  have hs : 3≤s ∧ s≤13 := by
    dsimp [s,x]
    split <;> omega
  have he : (s-9+9*H)%11=R%11 := by
    dsimp [s,x]
    split <;> omega
  by_cases h : s≤10
  · refine ⟨2,s-2,Or.inl rfl,?_,?_,?_⟩ <;> omega
  · refine ⟨6,s-6,Or.inr (Or.inr (Or.inl rfl)),?_,?_,?_⟩ <;> omega

/-- An interval of eleven consecutive possible sums contains a solution
to every residue for twice that sum. -/
theorem residue_sum_interval (R lo : Int) :
    ∃ s : Int, lo≤s ∧ s≤lo+10 ∧ (2*s)%11=R%11 := by
  refine ⟨lo+((6*R-lo)%11),?_,?_,?_⟩ <;> omega

/-- Even width: choose r=2,d=5. The old raw values at the first and
third ordinary pairs are 11 and 5+9H. Actual decimal splits of those
two pairs give every desired alternating residue (the middle raw18
pair has unique split9,9 and contributes zero). -/
theorem even_prefix_residue (R H : Int) (hH : bit H) :
    ∃ a0 a2 : Int, 2≤a0 ∧ a0≤9 ∧
      0≤a2 ∧ a2≤9 ∧ 0≤5+9*H-a2 ∧ 5+9*H-a2≤9 ∧
      (2*a0-11+2*a2-(5+9*H))%11=R%11 := by
  unfold bit at hH
  have eh : H=0 ∨ H=1 := by omega
  rcases eh with rfl|rfl
  · obtain ⟨s,hs0,hs1,hs2⟩ := residue_sum_interval (R+16) 2
    by_cases h : s≤9
    · refine ⟨s,0,?_⟩; omega
    · refine ⟨9,s-9,?_⟩; omega
  · obtain ⟨s,hs0,hs1,hs2⟩ := residue_sum_interval (R+25) 7
    by_cases h : s≤14
    · refine ⟨s-5,5,?_⟩; omega
    · refine ⟨9,s-9,?_⟩; omega

/-- The first-three replacement changes only six ordinary literal digits.
This arithmetic is the constant multiplicity bound for six decimal choices. -/
theorem six_digit_count : (10:Nat)^6=1000000 := by decide
theorem three_pair_count : (12:Nat)^3=1728 := by decide

def sumMass : List Nat → Nat
  | [] => 0
  | x::xs => x+sumMass xs

/-- Finite local weight inequality for one bounded fiber. Integers
represent arbitrary rational weights after a common denominator at
one fixed actual width. -/
theorem list_mass_bound (xs : List Nat) (C w : Nat)
    (h : ∀ x, x∈xs → x≤C*w) :
    sumMass xs≤xs.length*C*w := by
  induction xs with
  | nil => simp [sumMass]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    calc
      sumMass (x::xs) = x+sumMass xs := rfl
      _ ≤ C*w+xs.length*C*w := Nat.add_le_add hx ht
      _ = (x::xs).length*C*w := by
        simp [List.length_cons,Nat.add_mul,Nat.add_comm]

structure Fiber where
  sourceWeights : List Nat
  targetWeight : Nat

def sourceMass : List Fiber → Nat
  | [] => 0
  | g::gs => sumMass g.sourceWeights+sourceMass gs
def targetMass : List Fiber → Nat
  | [] => 0
  | g::gs => g.targetWeight+targetMass gs

/-- If source labels partition into fibers of a width-preserving
replacement, each of size at most K and each weight at most C times
the replacement's weight, the replacement image carries at least
the reciprocal constant fraction. Distinct fiber labels count target
weights only once. This is combinatorics, not an actual orbit claim. -/
theorem grouped_mass_bound (gs : List Fiber) (K C : Nat)
    (h : ∀ g, g∈gs →
      g.sourceWeights.length≤K ∧
      ∀ x, x∈g.sourceWeights → x≤C*g.targetWeight) :
    sourceMass gs≤(K*C)*targetMass gs := by
  induction gs with
  | nil => simp [sourceMass,targetMass]
  | cons g gs ih =>
    have hg := h g (by simp)
    have hbound := list_mass_bound g.sourceWeights C g.targetWeight hg.2
    have hlen := Nat.mul_le_mul_right g.targetWeight (Nat.mul_le_mul_right C hg.1)
    have hfirst := Nat.le_trans hbound hlen
    have hrest := ih (fun g' hg' => h g' (by simp [hg']))
    simp only [sourceMass,targetMass,Nat.mul_add]
    exact Nat.add_le_add hfirst hrest

#print axioms path_append
#print axioms all_cut_prefix
#print axioms replacement_suffix
#print axioms odd_prefix_residue
#print axioms residue_sum_interval
#print axioms even_prefix_residue
#print axioms six_digit_count
#print axioms three_pair_count
#print axioms list_mass_bound
#print axioms grouped_mass_bound

/-- An exact flat ordinary-column relation retaining all carry bits. -/
def FlatEdge (s t : Port) (q v : Int) : Prop :=
  goodPort s ∧ goodPort t ∧ 0≤q ∧ q≤18 ∧
  digit (q+s.l-10*t.l) ∧ digit (q+t.h-10*s.h) ∧
  v=2*q+s.l+t.h-10*(t.l+s.h)

/-- A single 18 has a third off-diagonal 10→01 case; it cannot
be followed by another18. -/
theorem flat18_cases (s t : Port) (q : Int) (h : FlatEdge s t q 18) :
    (s.l=0 ∧ s.h=0 ∧ t.l=0 ∧ t.h=0) ∨
    (s.l=1 ∧ s.h=1 ∧ t.l=1 ∧ t.h=1) ∨
    (s.l=1 ∧ s.h=0 ∧ t.l=0 ∧ t.h=1) := by
  unfold FlatEdge goodPort bit digit at h
  omega

theorem flat9_from_diagonal (s t : Port) (q : Int)
    (h : FlatEdge s t q 9) (hd : s.l=s.h) : t.l≠t.h := by
  unfold FlatEdge goodPort bit digit at h
  omega

theorem flat0_cases (s t : Port) (q : Int) (h : FlatEdge s t q 0) :
    (s.l=0 ∧ s.h=0 ∧ t.l=0 ∧ t.h=0) ∨
    (s.l=1 ∧ s.h=1 ∧ t.l=1 ∧ t.h=1) ∨
    (s.l=0 ∧ s.h=1 ∧ t.l=1 ∧ t.h=0) := by
  unfold FlatEdge goodPort bit digit at h
  omega

theorem flat_block_impossible (s0 s1 s2 s3 s4 s5 : Port)
    (q0 q1 q2 q3 q4 : Int)
    (h0 : FlatEdge s0 s1 q0 18) (h1 : FlatEdge s1 s2 q1 18)
    (h2 : FlatEdge s2 s3 q2 9) (h3 : FlatEdge s3 s4 q3 0)
    (h4 : FlatEdge s4 s5 q4 0) : False := by
  have h18a := flat18_cases s0 s1 q0 h0
  have h18b := flat18_cases s1 s2 q1 h1
  have hd : s2.l=s2.h := by omega
  have ho := flat9_from_diagonal s2 s3 q2 h2 hd
  have h0a := flat0_cases s3 s4 q3 h3
  have h0b := flat0_cases s4 s5 q4 h4
  omega

/-- The interior reduced tape blocker forces the genuine parent's raw
word 18,18,9,0,0 independently of all previous/later carries. -/
theorem forced_internal_block (s0 s1 s2 s3 s4 s5 : Port)
    (h0 : Edge s0 s1 (9,9)) (h1 : Edge s1 s2 (9,9))
    (h2 : Edge s2 s3 (9,0)) (h3 : Edge s3 s4 (0,0))
    (h4 : Edge s4 s5 (0,0)) :
    9+9*s0.h=18 ∧ 9+9*s1.h=18 ∧ 9+9*s2.h=9 ∧
      9*s3.h=0 ∧ 9*s4.h=0 := by
  simp only [Edge,goodPort,bit,digit] at h0 h1 h2 h3 h4
  omega

/-- Seven pairs replace any seven ordinary paired columns of an
accepted inverse path, with all the original external ports retained. -/
theorem all_cut_internal_block (a b l h L H : Int)
    (ha : 1≤a ∧ a≤8) (hb : 1≤b ∧ b≤8)
    (hl : bit l) (hh : bit h) (hL : bit L) (hH : bit H) :
    Path ⟨l,h⟩ [(a,a),(9,9),(9,9),(9,0),(0,0),(0,0),(b,b)] ⟨L,H⟩ := by
  unfold bit at hl hh hL hH
  have h0 : Edge ⟨l,h⟩ ⟨h,1⟩ (a,a) := by
    simp [Edge,goodPort,bit,digit] <;> omega
  have h1 : Edge ⟨h,1⟩ ⟨1,1⟩ (9,9) := by
    simp [Edge,goodPort,bit,digit] <;> omega
  have h2 : Edge ⟨1,1⟩ ⟨1,0⟩ (9,9) := by simp [Edge,goodPort,bit,digit]
  have h3 : Edge ⟨1,0⟩ ⟨1,0⟩ (9,0) := by simp [Edge,goodPort,bit,digit]
  have h4 : Edge ⟨1,0⟩ ⟨0,0⟩ (0,0) := by simp [Edge,goodPort,bit,digit]
  have h5 : Edge ⟨0,0⟩ ⟨0,L⟩ (0,0) := by
    simp [Edge,goodPort,bit,digit] <;> omega
  have h6 : Edge ⟨0,L⟩ ⟨L,H⟩ (b,b) := by
    simp [Edge,goodPort,bit,digit] <;> omega
  exact Path.cons h0 (Path.cons h1 (Path.cons h2 (Path.cons h3
    (Path.cons h4 (Path.cons h5 (Path.cons h6 (Path.nil ⟨L,H⟩)))))))

/-- Odd-width literal source alternating charge of the block. -/
theorem odd_internal_residue (R h L : Int) :
    ∃ a b : Int, 1≤a ∧ a≤8 ∧ 1≤b ∧ b≤8 ∧
      (a+b+9*(h+L)-9)%11=R%11 := by
  let x := (R+9-9*(h+L))%11
  let s := if x<2 then x+11 else x
  have hs : 2≤s ∧ s≤12 := by
    dsimp [s,x]
    split <;> omega
  have he : (s+9*(h+L)-9)%11=R%11 := by
    dsimp [s,x]
    split <;> omega
  by_cases h9 : s≤9
  · refine ⟨1,s-1,?_⟩
    omega
  · refine ⟨5,s-5,?_⟩
    omega

/-- Even-width source: vary the actual low split of the first raw
1+9h and the asymmetric raw9. Their opposite place parities give
every residue while all other split choices can be retained. -/
theorem even_internal_residue (R h : Int) (hh : bit h) :
    ∃ a0 a3 : Int, digit a0 ∧ digit (1+9*h-a0) ∧
      digit a3 ∧ digit (9-a3) ∧
      (2*(a0-a3)+8-9*h)%11=R%11 := by
  unfold bit at hh
  have he : h=0 ∨ h=1 := by omega
  rcases he with rfl|rfl
  · obtain ⟨s,hs0,hs1,hs2⟩ := residue_sum_interval (R-8) (-9)
    by_cases hs : s≤0
    · refine ⟨0,-s,?_⟩
      unfold digit
      omega
    · refine ⟨1,0,?_⟩
      unfold digit
      omega
  · obtain ⟨s,hs0,hs1,hs2⟩ := residue_sum_interval (R+1) (-8)
    by_cases hs : s≤1
    · refine ⟨1,1-s,?_⟩
      unfold digit
      omega
    · refine ⟨s,0,?_⟩
      unfold digit
      omega

theorem fourteen_digit_count : (10:Nat)^14=100000000000000 := by decide
theorem seven_pair_count : (12:Nat)^7=35831808 := by decide

#print axioms flat18_cases
#print axioms flat9_from_diagonal
#print axioms flat0_cases
#print axioms flat_block_impossible
#print axioms forced_internal_block
#print axioms all_cut_internal_block
#print axioms odd_internal_residue
#print axioms even_internal_residue
#print axioms fourteen_digit_count
#print axioms seven_pair_count

end GrowthResetPrefixMass
