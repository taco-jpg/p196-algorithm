import P196.W20ScalarT240.Terminal13SevenElevenTwelveNinthAlgebra

namespace W20ScalarT240.Terminal13TwelveSixTenth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_cases : ∀ a : Fin 2, a=0 ∨ a=1 := by decide +kernel

theorem prior_six_ports (z a c : Nat) (q14 q15 q16 q17 : List Nat)
    (h : Terminal13SevenElevenTwelveNinth.ReducedProfile z a c q14 q15 q16 q17)
    (hz : z=6) : a=0 ∧ c=0 := by
  rcases h.2.2.2.2 with arm | arm
  · have impossible : (1 : Nat)=6 := arm.1.symm.trans hz
    cases impossible
  · exact ⟨arm.2.1,h.1⟩

def source12ten (k j i : Fin 2) (p : Nat) (b : Fin 2) (t : Nat) : List Nat :=
  [3,14,1+9*k.val,5+9*j.val,3+9*i.val,p,7+9*b.val,2,9,t]

def source12eleven (k j i : Fin 2) (p : Nat) (b : Fin 2) (y : Nat) : List Nat :=
  source12ten k j i p b 16 ++ [y]

def image13nine (k j i : Fin 2) (p : Nat) (b : Fin 2) (t f : Nat) : List Nat :=
  (step 12 (source12ten k j i p b t) f).take 9

def image13ten (k j i : Fin 2) (p : Nat) (b : Fin 2) (y g : Nat) : List Nat :=
  (step 12 (source12eleven k j i p b y) g).take 10

theorem ninth_image_formula (k j i : Fin 2) (p : Nat) (b : Fin 2) (t f : Nat)
    (hp : p=4 ∨ p=13) :
    (image13nine k j i p b t f).getD 8 0=t%10+(9+(t+f)/10)%10 := by
  rcases hp with rfl | rfl <;>
    rcases bit_cases k with rfl | rfl <;>
    rcases bit_cases j with rfl | rfl <;>
    rcases bit_cases i with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;> rfl

theorem ninth_image_value (k j i : Fin 2) (p : Nat) (b : Fin 2) (t f : Nat)
    (hp : p=4 ∨ p=13) (hcut : (t+f)/10=1) :
    (image13nine k j i p b t f).getD 8 0=t%10 := by
  rw [ninth_image_formula k j i p b t f hp,hcut]
  rfl

theorem source_ten_sixteen (t : Fin 19) (f : Fin 2)
    (hcut : (t.val+f.val)/10=1) (hvalue : t.val%10=6) : t.val=16 := by
  have tb : t.val≤18 := Nat.le_of_lt_succ t.isLt
  have fb : f.val≤1 := Nat.le_of_lt_succ f.isLt
  omega

theorem tenth_image_formula (k j i : Fin 2) (p : Nat) (b : Fin 2) (y g : Nat)
    (hp : p=4 ∨ p=13) :
    (image13ten k j i p b y g).getD 9 0=(y+1)%10+(16+(y+g)/10)%10 := by
  rcases hp with rfl | rfl <;>
    rcases bit_cases k with rfl | rfl <;>
    rcases bit_cases j with rfl | rfl <;>
    rcases bit_cases i with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;> rfl

private theorem sixteen_mod (f : Fin 2) : (16+f.val)%10=6+f.val := by
  rcases bit_cases f with rfl | rfl <;> rfl

theorem tenth_carry_value (k j i : Fin 2) (p : Nat) (b : Fin 2)
    (y : Nat) (f g : Fin 2) (hp : p=4 ∨ p=13)
    (hcut : f.val=(y+g.val)/10) :
    (image13ten k j i p b y g.val).getD 9 0=(y+1)%10+6+f.val := by
  rw [tenth_image_formula k j i p b y g.val hp,←hcut,sixteen_mod]
  omega

theorem incoming_six_source (y : Fin 19) (f g : Fin 2)
    (hcut : f.val=(y.val+g.val)/10)
    (hvalue : (y.val+1)%10+6+f.val=6) :
    y.val=9 ∧ f.val=0 ∧ g.val=0 := by
  have yb : y.val≤18 := Nat.le_of_lt_succ y.isLt
  rcases bit_cases f with rfl | rfl <;>
    rcases bit_cases g with rfl | rfl <;> omega

private theorem source_low_at_four : ∀ k j i b l : Fin 2,
    (norm (source12eleven k j i 4 b 9) l.val).2=1 := by decide +kernel

private theorem source_low_at_thirteen : ∀ k j i b l : Fin 2,
    (norm (source12eleven k j i 13 b 9) l.val).2=1 := by decide +kernel

theorem source_low_eleven (k j i : Fin 2) (p : Nat) (b l : Fin 2)
    (hp : p=4 ∨ p=13) : (norm (source12eleven k j i p b 9) l.val).2=1 := by
  rcases hp with rfl | rfl
  · exact source_low_at_four k j i b l
  · exact source_low_at_thirteen k j i b l

def row14 (x : Nat) (a : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,7,11,9,12,6,x] a.val).take 10
def row15 (x : Nat) (a b : Fin 2) : List Nat :=
  (step 14 (row14 x a) b.val).take 10
def row16 (x : Nat) (a b c : Fin 2) : List Nat :=
  (step 15 (row15 x a b) c.val).take 10
def row17 (x : Nat) (a b c d : Fin 2) : List Nat :=
  (step 16 (row16 x a b c) d.val).take 9

def Profile (x a b c d : Nat) (q14 q15 q16 q17 : List Nat) : Prop :=
  (x=6 ∧ a=0 ∧
    q14=[17,12,12,16,15,3,0,5,13,12] ∧
    q15=[8,11,6,10,13,9,3,5,9,7] ∧
    q16=[17,2,14,1,7,9,7,10,18,14+c] ∧
    q17=[10,7,6,8,16,16,8,10,14+c]) ∨
  (x=6 ∧ a=1 ∧
    q14=[17,12,12,16,15,3,0,5,13,13] ∧
    q15=[8,11,6,10,13,9,3,5,9,8] ∧
    q16=[17,2,14,1,7,9,7,10,18,16+c] ∧
    q17=[10,7,6,8,16,16,8,10,16+c]) ∨
  (x=7 ∧ a=0 ∧ c=0 ∧
    q14=[17,12,12,16,15,3,0,5,13,14] ∧
    q15=[8,11,6,10,13,9,3,5,9,9] ∧
    q16=[17,2,14,1,7,9,7,10,18,18] ∧
    q17=[10,7,6,8,16,16,8,10,18])

def ReducedProfile (x a c : Nat) (q14 q15 q16 q17 : List Nat) : Prop :=
  (x=6 ∧ a=1 ∧
    q14=[17,12,12,16,15,3,0,5,13,13] ∧
    q15=[8,11,6,10,13,9,3,5,9,8] ∧
    q16=[17,2,14,1,7,9,7,10,18,16+c] ∧
    q17=[10,7,6,8,16,16,8,10,16+c]) ∨
  (x=7 ∧ a=0 ∧ c=0 ∧
    q14=[17,12,12,16,15,3,0,5,13,14] ∧
    q15=[8,11,6,10,13,9,3,5,9,9] ∧
    q16=[17,2,14,1,7,9,7,10,18,18] ∧
    q17=[10,7,6,8,16,16,8,10,18])

private def Gate (x : Nat) (a b c d : Fin 2) : Prop :=
  (x+a.val)/10=0 →
  ((row15 x a b).getD 9 0+c.val)/10=0 →
  Profile x a.val b.val c.val d.val (row14 x a) (row15 x a b)
    (row16 x a b c) (row17 x a b c d)

set_option synthInstance.maxSize 8192 in
private noncomputable instance (x : Nat) (a b c d : Fin 2) : Decidable (Gate x a b c d) := by
  unfold Gate Profile
  infer_instance

private theorem at_six : ∀ a b c d : Fin 2, Gate 6 a b c d := by decide +kernel
private theorem at_seven : ∀ a b c d : Fin 2, Gate 7 a b c d := by decide +kernel
private theorem at_eight : ∀ a b c d : Fin 2, Gate 8 a b c d := by decide +kernel
private theorem at_nine : ∀ a b c d : Fin 2, Gate 9 a b c d := by decide +kernel

private theorem source_cases (x a : Nat) (lo : 6≤x) (gate : (x+a)/10=0) :
    x=6 ∨ x=7 ∨ x=8 ∨ x=9 := by omega

theorem certificate (x : Nat) (a b c d : Fin 2) (lo : 6≤x)
    (gate13 : (x+a.val)/10=0)
    (gate15 : ((row15 x a b).getD 9 0+c.val)/10=0) :
    Profile x a.val b.val c.val d.val (row14 x a) (row15 x a b)
      (row16 x a b c) (row17 x a b c d) := by
  rcases source_cases x a.val lo gate13 with rfl | rfl | rfl | rfl
  · exact at_six a b c d gate13 gate15
  · exact at_seven a b c d gate13 gate15
  · exact at_eight a b c d gate13 gate15
  · exact at_nine a b c d gate13 gate15

theorem profile_reduce (x a b c d : Nat) (q14 q15 q16 q17 : List Nat)
    (h : Profile x a b c d q14 q15 q16 q17) (excluded : ¬(x=6 ∧ a=0)) :
    ReducedProfile x a c q14 q15 q16 q17 := by
  rcases h with h | h | h
  · exact False.elim (excluded ⟨h.1,h.2.1⟩)
  · exact Or.inl h
  · exact Or.inr h

theorem reduced_high17 (x a : Nat) (c e : Fin 2) (q14 q15 q16 q17 : List Nat)
    (h : ReducedProfile x a c.val q14 q15 q16 q17) :
    (q17.getD 8 0+e.val)/10=1 := by
  rcases h with h | h
  · rw [h.2.2.2.2.2]
    rcases bit_cases c with rfl | rfl <;> rcases bit_cases e with rfl | rfl <;> rfl
  · rw [h.2.2.2.2.2.2]
    rcases bit_cases e with rfl | rfl <;> rfl

#print axioms prior_six_ports
#print axioms ninth_image_value
#print axioms source_ten_sixteen
#print axioms tenth_carry_value
#print axioms incoming_six_source
#print axioms source_low_eleven
#print axioms certificate
#print axioms profile_reduce
#print axioms reduced_high17
end W20ScalarT240.Terminal13TwelveSixTenth
