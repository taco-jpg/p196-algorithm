import P196.W20ScalarT240.Terminal13SevenTenThirteenEighteenAlgebra
import P196.W20ScalarT240.Terminal13SevenTenThirteenIncomingAlgebra

namespace W20ScalarT240.Terminal13SevenTenThirteenEighteenIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def source17 (t : Nat) : List Nat := [10,7,6,8,11,13,18,9,t]
def source18 (u : Nat) : List Nat := [1,15,12,17,3,8,17,9,u]
def next18 (t a : Nat) : Nat := (t+1)%10+(t+a)%10
def next19 (u b : Nat) : Nat := (u+1)%10+(9+(u+b)/10)%10

theorem next17_value (t a : Nat) :
    (step 17 (source17 t) a).getD 8 0=next18 t a := by rfl

theorem next18_value (u b : Nat) :
    (step 18 (source18 u) b).getD 8 0=next19 u b := by rfl

def NextCases (t u v a b c : Nat) : Prop :=
  (t=4 ∨ t=9) ∧ a=0 ∧ b=0 ∧ c=0 ∧ u=9 ∧ v=9

set_option synthInstance.maxSize 16384 in
private theorem next_finite : ∀ t : Fin 10, ∀ a b c : Fin 2,
    (t.val+a.val)/10=0 →
    (next18 t.val a.val+b.val)/10=0 →
    (next19 (next18 t.val a.val) b.val+c.val)/10=0 →
    NextCases t.val (next18 t.val a.val) (next19 (next18 t.val a.val) b.val)
      a.val b.val c.val := by
  unfold NextCases next18 next19
  decide +kernel

theorem next_certificate (t : Fin 19) (a b c : Fin 2)
    (g17 : (t.val+a.val)/10=0)
    (g18 : (next18 t.val a.val+b.val)/10=0)
    (g19 : (next19 (next18 t.val a.val) b.val+c.val)/10=0) :
    NextCases t.val (next18 t.val a.val) (next19 (next18 t.val a.val) b.val)
      a.val b.val c.val := by
  have ht : t.val<10 := by omega
  exact next_finite ⟨t.val,ht⟩ a b c g17 g18 g19

def source13 (y z : Nat) : List Nat := [8,6,6,8,7,10,8,9,y,z]
def source14 (v u : Nat) : List Nat := [17,12,12,16,15,0,18,9,v,u]
def source15 (v u : Nat) : List Nat := [8,11,6,10,13,6,9,9,v,u]
def source16 (v u : Nat) : List Nat := [17,2,14,1,7,13,18,18,v,u]
def lowU (z a : Nat) : Nat := z%10+(z+a)%10
def highU (z a : Nat) : Nat := (z+1)%10+(z+a)%10
def smallV (u b : Nat) : Nat := (u+1)%10+(9+(u+b)/10)%10
def highV (u b : Nat) : Nat := (u+1)%10+(13+(u+b)/10)%10
def smallU (y z a : Nat) : Nat := if y=9 then lowU z a else highU z a
def middleW (v c : Nat) : Nat := v%10+(v+c)%10
def smallT (w d : Nat) : Nat := w%10+((w+d)/10)%10
def highT (w d : Nat) : Nat := (w+1)%10+(9+(w+d)/10)%10

theorem source13_nine_value (z a : Nat) :
    (step 13 (source13 9 z) a).getD 9 0=lowU z a := by rfl

theorem source13_high_value (y z a : Nat) (hy : y=14 ∨ y=16) :
    (step 13 (source13 y z) a).getD 9 0=highU z a := by
  rcases hy with rfl | rfl <;> rfl

theorem source13_small_value (y z a : Nat) (hy : y=9 ∨ y=14) :
    (step 13 (source13 y z) a).getD 9 0=smallU y z a := by
  rcases hy with rfl | rfl <;> rfl

theorem source14_small_value (u b : Nat) :
    (step 14 (source14 9 u) b).getD 9 0=smallV u b := by rfl

theorem source14_high_value (u b : Nat) :
    (step 14 (source14 13 u) b).getD 9 0=highV u b := by rfl

theorem source15_value (v u c : Nat) (hv : v=0 ∨ v=4) :
    (step 15 (source15 v u) c).getD 9 0=middleW u c := by
  rcases hv with rfl | rfl <;> rfl

theorem source16_small_value (w d : Nat) :
    (step 16 (source16 0 w) d).getD 8 0=smallT w d := by
  change w%10+(0+(w+d)/10)%10=w%10+((w+d)/10)%10
  rw [Nat.zero_add]

theorem source16_high_value (w d : Nat) :
    (step 16 (source16 9 w) d).getD 8 0=highT w d := by rfl

def LowCases (z a c d t : Nat) : Prop :=
  (z=15 ∧ a=1 ∧ c=0 ∧ t=4) ∨
  (z=16 ∧ a=1 ∧ c=1 ∧ d=0 ∧ t=9) ∨
  (z=17 ∧ a=1 ∧ c=1 ∧ t=4)

def HighCases (z a c d t : Nat) : Prop :=
  (z=15 ∧ a=0 ∧ c=0 ∧ t=4) ∨
  (z=16 ∧ a=0 ∧ c=1 ∧ d=0 ∧ t=9) ∨
  (z=17 ∧ a=0 ∧ c=1 ∧ t=4) ∨
  (z=18 ∧ a=1 ∧ c=0 ∧ t=9)

set_option synthInstance.maxSize 16384 in
theorem low_source : ∀ z : Fin 19, ∀ a b c d : Fin 2,
    (z.val+a.val)/10=1 →
    (lowU z.val a.val+b.val)/10=1 →
    (smallV (lowU z.val a.val) b.val+c.val)/10=0 →
    (smallT (middleW (smallV (lowU z.val a.val) b.val) c.val) d.val=4 ∨
      smallT (middleW (smallV (lowU z.val a.val) b.val) c.val) d.val=9) →
    LowCases z.val a.val c.val d.val
      (smallT (middleW (smallV (lowU z.val a.val) b.val) c.val) d.val) := by
  unfold LowCases lowU smallV middleW smallT
  decide +kernel

set_option synthInstance.maxSize 16384 in
theorem high_source : ∀ z : Fin 19, ∀ a b c d : Fin 2,
    (z.val+a.val)/10=1 →
    (highU z.val a.val+b.val)/10=1 →
    (smallV (highU z.val a.val) b.val+c.val)/10=0 →
    (smallT (middleW (smallV (highU z.val a.val) b.val) c.val) d.val=4 ∨
      smallT (middleW (smallV (highU z.val a.val) b.val) c.val) d.val=9) →
    HighCases z.val a.val c.val d.val
      (smallT (middleW (smallV (highU z.val a.val) b.val) c.val) d.val) := by
  unfold HighCases highU smallV middleW smallT
  decide +kernel

theorem small_source (y : Nat) (z : Fin 19) (a b c d : Fin 2)
    (hy : y=9 ∨ y=14) (g13 : (z.val+a.val)/10=1)
    (g14 : (smallU y z.val a.val+b.val)/10=1)
    (g15 : (smallV (smallU y z.val a.val) b.val+c.val)/10=0)
    (target : smallT (middleW (smallV (smallU y z.val a.val) b.val) c.val) d.val=4 ∨
      smallT (middleW (smallV (smallU y z.val a.val) b.val) c.val) d.val=9) :
    (y=9 ∧ LowCases z.val a.val c.val d.val
      (smallT (middleW (smallV (smallU y z.val a.val) b.val) c.val) d.val)) ∨
    (y=14 ∧ HighCases z.val a.val c.val d.val
      (smallT (middleW (smallV (smallU y z.val a.val) b.val) c.val) d.val)) := by
  rcases hy with rfl | rfl
  · exact Or.inl ⟨rfl,low_source z a b c d g13 g14 g15 target⟩
  · exact Or.inr ⟨rfl,high_source z a b c d g13 g14 g15 target⟩

theorem high_impossible : ∀ z : Fin 19, ∀ a b c d : Fin 2,
    (z.val+a.val)/10=1 →
    (highV (highU z.val a.val) b.val+c.val)/10=1 →
    (middleW (highV (highU z.val a.val) b.val) c.val+d.val)/10=1 →
    (highT (middleW (highV (highU z.val a.val) b.val) c.val) d.val=4 ∨
      highT (middleW (highV (highU z.val a.val) b.val) c.val) d.val=9) → False := by
  unfold highU highV middleW highT
  decide +kernel

theorem small_lower (y z a c d t : Nat)
    (p : (y=9 ∧ LowCases z a c d t) ∨ (y=14 ∧ HighCases z a c d t)) :
    (y=9 ∨ y=14) ∧ 15≤z := by
  rcases p with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rcases h with h | h | h <;> omega
  · rcases h with h | h | h | h <;> omega

theorem high_refined (z a c d t : Nat) (hz : z≤17)
    (p : HighCases z a c d t) :
    (z=15 ∧ a=0 ∧ c=0 ∧ t=4) ∨
    (z=16 ∧ a=0 ∧ c=1 ∧ d=0 ∧ t=9) ∨
    (z=17 ∧ a=0 ∧ c=1 ∧ t=4) := by
  rcases p with p | p | p | p
  · exact Or.inl p
  · exact Or.inr (Or.inl p)
  · exact Or.inr (Or.inr p)
  · omega

theorem incoming_ninth_cases (k j i : Fin 2) (p q r s t l b d a y : Nat)
    (tb : t≤18) (lb : l≤1) (bb : b≤1) (db : d≤1) (ab : a≤1)
    (pp : p=4 ∨ p=13) (qq : q=6+9*b) (rr : r=2 ∨ r=11)
    (ss : s=7+9*d) (cut9 : a=(t+l)/10)
    (ys : y=9 ∨ y=14)
    (value : (Terminal13SevenTenThirteenIncoming.image9 k j i p q r s t l).getD 8 0=y) :
    (y=9 ∧ (t=2 ∨ t=11)) ∨ (y=14 ∧ (t=7 ∨ t=16)) := by
  have low7 := Terminal13SevenTenThirteenIncoming.low_seven p q i.val b
    (Nat.le_of_lt_succ i.isLt) bb pp qq
  have low9 : (s+(r+(q+(p+i.val)/10)/10)/10)/10=d := by
    rw [low7,ss]
    have ds : d=0 ∨ d=1 := by omega
    rcases rr with rfl | rfl <;> rcases ds with rfl | rfl <;> omega
  rw [Terminal13SevenTenThirteenIncoming.image9_value,low9,←cut9,ss] at value
  have ds : d=0 ∨ d=1 := by omega
  have ac : a=0 ∨ a=1 := by omega
  rcases ds with rfl | rfl <;> rcases ac with rfl | rfl <;>
    rcases ys with rfl | rfl <;> omega

theorem physical_ten (base t z : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160)
    (ts : t=2 ∨ t=7 ∨ t=11 ∨ t=16) (zl : 15≤z)
    (vt : t=scalar (base+12)) (vz : z=scalar (base+13)) : False := by
  rcases hb with rfl | rfl | rfl
  · change t=8 at vt
    omega
  · change t=14 at vt
    omega
  · change z=4 at vz
    omega

def source11 (k j i : Fin 2) (p q r s t z : Nat) : List Nat :=
  Terminal13SevenTenThirteenIncoming.source10 k j i p q r s t ++ [z]

def image10 (k j i : Fin 2) (p q r s t z n : Nat) : List Nat :=
  (step 12 (source11 k j i p q r s t z) n).take 10

private theorem bit_cases : ∀ b : Fin 2, b=0 ∨ b=1 := by decide +kernel

theorem image10_value (k j i : Fin 2) (p q r s t z n : Nat) :
    (image10 k j i p q r s t z n).getD 9 0=
      (z+(t+(s+(r+(q+(p+i.val)/10)/10)/10)/10)/10)%10+
        (t+(z+n)/10)%10 := by
  rcases bit_cases k with rfl | rfl <;>
    rcases bit_cases j with rfl | rfl <;>
    rcases bit_cases i with rfl | rfl <;> rfl

theorem incoming_tenth_upper (k j i : Fin 2) (p q r s t z n l y : Nat)
    (lb : l≤1) (cut10 : l=(z+n)/10)
    (ts : (y=9 ∧ (t=2 ∨ t=11)) ∨ (y=14 ∧ (t=7 ∨ t=16))) :
    (y=9 → (image10 k j i p q r s t z n).getD 9 0≤12) ∧
    (y=14 → (image10 k j i p q r s t z n).getD 9 0≤17) := by
  simp only [image10_value,←cut10]
  have first : (z+(t+(s+(r+(q+(p+i.val)/10)/10)/10)/10)/10)%10≤9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0<10))
  rcases ts with ⟨rfl,ht⟩ | ⟨rfl,ht⟩
  · have reflected : (t+l)%10≤3 := by
      rcases ht with rfl | rfl <;> omega
    constructor <;> intro h <;> omega
  · have reflected : (t+l)%10≤8 := by
      rcases ht with rfl | rfl <;> omega
    constructor <;> intro h <;> omega

#print axioms next_certificate
#print axioms low_source
#print axioms high_source
#print axioms high_impossible
#print axioms small_lower
#print axioms high_refined
#print axioms incoming_ninth_cases
#print axioms physical_ten
#print axioms image10_value
#print axioms incoming_tenth_upper
end W20ScalarT240.Terminal13SevenTenThirteenEighteenIncoming
