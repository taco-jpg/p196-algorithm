import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSixteenTwoEightIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- A symbolic inverse for one reflected coefficient; the two actual
carry inlets remain separate. -/
theorem reflected_preimage (a b z l e : Nat)
    (ha : 1≤a) (ha8 : a≤8) (hb : 1≤b) (hb8 : b≤8)
    (hz : z≤18) (hl : l≤1) (he : e≤1)
    (image : (z+l)%10+(a+9*l+(z+e)/10)%10=a+b) :
    z=b ∨ z=b+9 := by
  have bits : l=0 ∨ l=1 := by omega
  rcases bits with rfl | rfl
  · simp only [Nat.mul_zero,Nat.add_zero] at image
    by_cases small : z≤8
    · have quotient : (z+e)/10=0 := by omega
      have digitZ : z%10=z := Nat.mod_eq_of_lt (by omega)
      have digitA : a%10=a := Nat.mod_eq_of_lt (by omega)
      rw [quotient,Nat.add_zero,digitZ,digitA] at image
      exact Or.inl (by omega)
    · by_cases nine : z=9
      · have quotient : (z+e)/10≤1 := by omega
        have digitA : (a+(z+e)/10)%10=a+(z+e)/10 :=
          Nat.mod_eq_of_lt (by omega)
        rw [digitA,nine] at image
        omega
      · have quotient : (z+e)/10=1 := by omega
        have digitZ : z%10=z-10 := by omega
        have digitA : (a+1)%10=a+1 := Nat.mod_eq_of_lt (by omega)
        rw [quotient,digitZ,digitA] at image
        exact Or.inr (by omega)
  · simp only [Nat.mul_one] at image
    by_cases small : z≤8
    · have quotient : (z+e)/10=0 := by omega
      have digitZ : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
      have digitA : (a+9)%10=a-1 := by omega
      rw [quotient,Nat.add_zero,digitZ,digitA] at image
      exact Or.inl (by omega)
    · by_cases nine : z=9
      · have quotient : (z+e)/10≤1 := by omega
        have digitA : (a+9+(z+e)/10)%10=a-1+(z+e)/10 := by omega
        rw [digitA,nine] at image
        omega
      · have quotient : (z+e)/10=1 := by omega
        have digitZ : (z+1)%10=z-9 := by omega
        have digitA : (a+9+1)%10=a := by omega
        rw [quotient,digitZ,digitA] at image
        exact Or.inr (by omega)

theorem pair_tag (b z l : Nat) (hb : 1≤b) (hb8 : b≤8)
    (hl : l≤1) (values : z=b ∨ z=b+9) :
    z=b+9*((z+l)/10) := by
  rcases values with low | high
  · have quotient : (b+l)/10=0 := by omega
    rw [low,quotient,Nat.mul_zero,Nat.add_zero]
  · have quotient : (b+9+l)/10=1 := by omega
    rw [high,quotient,Nat.mul_one]

theorem incoming_lower (r z l e : Nat)
    (tag : r=8+9*l) (hz : z≤18) (hl : l≤1) (he : e≤1) :
    7≤(z+l)%10+(r+(z+e)/10)%10 := by
  have quotient : (z+e)/10≤1 := by omega
  have bits : l=0 ∨ l=1 := by omega
  rcases bits with rfl | rfl
  · have rvalue : r=8 := by omega
    have digit : (r+(z+e)/10)%10=r+(z+e)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [digit]
    omega
  · have rvalue : r=17 := by omega
    have digit : (r+(z+e)/10)%10=7+(z+e)/10 := by omega
    rw [digit]
    omega

theorem seven_incoming (r z l e : Nat)
    (tag : r=8+9*l) (hz : z≤18) (hl : l≤1) (he : e≤1)
    (image : (z+l)%10+(r+(z+e)/10)%10=7) :
    r=17 ∧ l=1 ∧ z=9 ∧ e=0 := by
  have quotient : (z+e)/10≤1 := by omega
  have bits : l=0 ∨ l=1 := by omega
  rcases bits with zero | one
  · have rvalue : r=8 := by omega
    have digit : (r+(z+e)/10)%10=r+(z+e)/10 :=
      Nat.mod_eq_of_lt (by omega)
    rw [digit] at image
    omega
  · have rvalue : r=17 := by omega
    have digit : (r+(z+e)/10)%10=7+(z+e)/10 := by omega
    rw [digit,one] at image
    have qzero : (z+e)/10=0 := by omega
    have zbound : z≤9 := by omega
    have zvalue : z=9 := by
      by_cases nine : z=9
      · exact nine
      · have rem : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
        rw [rem] at image
        omega
    exact ⟨rvalue,one,zvalue,by omega⟩

def next54 (y a : Nat) : Nat := (y+1)%10+(y+a)%10
def next55 (u b : Nat) : Nat := u%10+((u+b)/10)%10
def next56 (r c : Nat) : Nat := (r+1)%10+(r+c)%10
def next57 (t d : Nat) : Nat := t%10+((t+d)/10)%10
def next58 (j e : Nat) : Nat := j%10+(j+e)%10
def next59 (k f : Nat) : Nat := (k+1)%10+(11+(k+f)/10)%10
def next60 (n g : Nat) : Nat := n%10+(n+g)%10
def next61 (p h : Nat) : Nat := (p+1)%10+(16+(p+h)/10)%10

theorem ninth54_image (y a : Nat) :
    ((step 53 [12,10,5,6,7,6,4,10,y] a).take 9).getD 8 0=
      next54 y a := by rfl
theorem ninth55_image (u b : Nat) :
    ((step 54 [5,1,11,12,14,12,9,0,u] b).take 9).getD 8 0=
      next55 u b := by
  change (u+0)%10+(0+(u+b)/10)%10=next55 u b
  simp only [next55,Nat.add_zero,Nat.zero_add]
theorem ninth56_image (r c : Nat) :
    ((step 55 [7,6,3,5,8,8,2,10,r] c).take 9).getD 8 0=
      next56 r c := by rfl
theorem eighth57_image (t d : Nat) :
    ((step 56 [14,12,6,10,16,16,5,0,t] d).take 8).getD 7 0=
      next57 t d := by
  change (t+0)%10+(0+(t+d)/10)%10=next57 t d
  simp only [next57,Nat.add_zero,Nat.zero_add]
theorem eighth58_image (j e : Nat) :
    ((step 57 [8,9,7,8,14,12,5,j] e).take 8).getD 7 0=
      next58 j e := by rfl
theorem eighth59_image (k f : Nat) :
    ((step 58 [16,18,14,17,9,5,11,k] f).take 8).getD 7 0=
      next59 k f := by rfl
theorem eighth60_image (n g : Nat) :
    ((step 59 [15,16,14,13,7,15,7,n] g).take 8).getD 7 0=
      next60 n g := by rfl
theorem seventh61_image (p h : Nat) :
    ((step 60 [11,14,10,7,16,10,16,p] h).take 7).getD 6 0=
      next61 p h := by rfl

def LatePort (j e g h k n p : Nat) : Prop :=
  (j=3 ∧ e=1 ∧ g=1 ∧ h=1 ∧ k=7 ∧ n=9 ∧ p=9) ∨
  (j=4 ∧ e=0 ∧ g=0 ∧ k=8 ∧ n=10 ∧ p=0) ∨
  (j=8 ∧ e=0 ∧ g=1 ∧ h=1 ∧ k=16 ∧ n=9 ∧ p=9) ∨
  (j=8 ∧ e=1 ∧ g=0 ∧ k=17 ∧ n=10 ∧ p=0)

/-- Only this new four-edge implication is checked over 160 cells. -/
theorem late_ports (j : Fin 10) (e f g h : Fin 2)
    (first : (j.val+e.val)/10=0)
    (third : (next59 (next58 j.val e.val) f.val+g.val)/10=1)
    (last : next61 (next60 (next59 (next58 j.val e.val) f.val) g.val) h.val=7) :
    LatePort j.val e.val g.val h.val
      (next58 j.val e.val)
      (next59 (next58 j.val e.val) f.val)
      (next60 (next59 (next58 j.val e.val) f.val) g.val) := by
  revert j e f g h
  unfold LatePort
  decide +kernel

theorem late_values (j e g h k n p : Nat) (port : LatePort j e g h k n p) :
    j=3 ∨ j=4 ∨ j=8 := by
  rcases port with p | p | p | p
  · exact Or.inl p.1
  · exact Or.inr (Or.inl p.1)
  · exact Or.inr (Or.inr p.1)
  · exact Or.inr (Or.inr p.1)

def SourcePort (y a c u r t j : Nat) : Prop :=
  (y=7 ∧ a=0 ∧ c=0 ∧ u=15 ∧ r=6 ∧ t=13 ∧ j=4) ∨
  (y=8 ∧ a=0 ∧ c=0 ∧ u=17 ∧ r=8 ∧ t=17 ∧ j=8)

/-- The earlier source join has 48 new cells; the two other inlets stay free. -/
theorem source_ports (i : Fin 3) (a b c d : Fin 2)
    (first : (7+i.val+a.val)/10=0)
    (third : (next55 (next54 (7+i.val) a.val) b.val+c.val)/10=0)
    (later : next57 (next56 (next55 (next54 (7+i.val) a.val) b.val) c.val) d.val=3 ∨
      next57 (next56 (next55 (next54 (7+i.val) a.val) b.val) c.val) d.val=4 ∨
      next57 (next56 (next55 (next54 (7+i.val) a.val) b.val) c.val) d.val=8) :
    SourcePort (7+i.val) a.val c.val
      (next54 (7+i.val) a.val)
      (next55 (next54 (7+i.val) a.val) b.val)
      (next56 (next55 (next54 (7+i.val) a.val) b.val) c.val)
      (next57 (next56 (next55 (next54 (7+i.val) a.val) b.val) c.val) d.val) := by
  revert i a b c d
  unfold SourcePort
  decide +kernel

#print axioms reflected_preimage
#print axioms pair_tag
#print axioms incoming_lower
#print axioms seven_incoming
#print axioms ninth54_image
#print axioms ninth55_image
#print axioms ninth56_image
#print axioms eighth57_image
#print axioms eighth58_image
#print axioms eighth59_image
#print axioms eighth60_image
#print axioms seventh61_image
#print axioms late_ports
#print axioms late_values
#print axioms source_ports
end W20ScalarT240.Terminal56SixSixteenSixteenTwoEightIncoming
