import P196.W20ScalarT240.Terminal73TwelveFourClosedAlgebra

namespace W20ScalarT240.Terminal73TwelveEightFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def late76 (q : Nat) (c : Fin 2) : List Nat :=
  (step 75 [10,10,11,14,q] c.val).take 5
def late77 (q : Nat) (c d : Fin 2) : List Nat :=
  (step 76 (late76 q c) d.val).take 4
def late78 (q : Nat) (c d e : Fin 2) : List Nat :=
  (step 77 (late77 q c d) e.val).take 4
def late79 (q : Nat) (c d e f : Fin 2) : List Nat :=
  (step 78 (late78 q c d e) f.val).take 4
def late80 (q : Nat) (c d e f g : Fin 2) : List Nat :=
  (step 79 (late79 q c d e f) g.val).take 4

def LateGate (q : Nat) (c d e f g : Fin 2) : Prop :=
  (q+c.val)/10=0 ∧
  ((late76 q c).getD 4 0+d.val)/10=1 ∧
  ((late77 q c d).getD 3 0+e.val)/10=0 ∧
  ((late79 q c d e f).getD 3 0+g.val)/10=1 ∧
  (late76 q c).take 4=[1,2,4,9] ∧
  (late77 q c d).take 3=[3,6,14] ∧
  (late78 q c d e).take 3=[7,13,8] ∧
  (late79 q c d e f).take 3=[8,11,12] ∧
  (late80 q c d e f g).take 3=[17,3,6] ∧
  (late80 q c d e f g).getD 3 0∈[0,1,2,10,11]

/-- Only the common algebraic tail is reused. The two literal zeros below
are not claimed to be the actual73/74 carries of a new caller. -/
theorem late_nine_closed (c d e f g : Fin 2)
    (gate : LateGate 9 c d e f g) : False := by
  rcases gate with ⟨gc,gd,ge,gg,s76,s77,s78,s79,s80,nextAllowed⟩
  exact Terminal73TwelveFourClosed.fifth_zero_closed 0 0 c d e f g
    ⟨by decide,by decide,gc,gd,ge,gg,by decide,
      s76,s77,s78,s79,s80,nextAllowed⟩

theorem source73_coordinate (x a : Nat) :
    ((step 73 [11,12,12,8,x] a).take 5).getD 4 0=
      x%10+(x+a)%10 := by
  rfl

theorem source74_coordinate (p b : Nat) (hp : p≤18) (hb : b≤1) :
    ((step 74 [4,6,5,18,p] b).take 5).getD 4 0=
      (p+1)%10+8+(p+b)/10 := by
  change (p+1)%10+(18+(p+b)/10)%10=(p+1)%10+8+(p+b)/10
  have quotient : (p+b)/10≤1 := by omega
  omega

theorem early_selected (x p q a b c : Nat)
    (hx : x≤18) (hp : p≤18) (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (source : (x+a)/10=1)
    (image74 : p=x%10+(x+a)%10)
    (image75 : q=(p+1)%10+8+(p+b)/10)
    (target : (q+c)/10=0) (notNine : q≠9) :
    (x=9 ∨ x=14) ∧ a=1 ∧ p=9 ∧ b=0 ∧ q=8 := by
  have smallQ : q≤9 := by omega
  have choices : p=0 ∨ p=9 ∨ p=10 := by omega
  have pNine : p=9 := by
    rcases choices with zero | nine | ten
    · subst p
      simp only [Nat.zero_add] at image75
      change q=9+b/10 at image75
      omega
    · exact nine
    · subst p
      change q=9+(10+b)/10 at image75
      omega
  have bZero : b=0 := by
    rw [pNine] at image75
    change q=8+(9+b)/10 at image75
    omega
  have qEight : q=8 := by
    rw [pNine,bZero] at image75
    exact image75
  have xCases : x=9 ∨ 10≤x := by omega
  have selected : (x=9 ∨ x=14) ∧ a=1 := by
    rcases xCases with nine | high
    · exact ⟨Or.inl nine,by omega⟩
    · have divX : x/10=1 := by omega
      have modX : x%10=x-10 := by omega
      have modXA : (x+a)%10=x+a-10 := by omega
      rw [modX,modXA] at image74
      exact ⟨Or.inr (by omega),by omega⟩
  exact ⟨selected.1,selected.2,pNine,bZero,qEight⟩

def TailSelected (c d e f g : Fin 2) : Prop :=
  c.val=0 ∧
  ((e.val=0 ∧ g.val=1) ∨ (e.val=1 ∧ g.val=0)) ∧
  late76 8 c=[1,2,4,9,17] ∧
  late77 8 c d=[3,6,14,7] ∧
  late78 8 c d e=[7,13,8,15+e.val] ∧
  late79 8 c d e f=[8,11,12,14+e.val] ∧
  late80 8 c d e f g=[17,3,6,10+e.val]

private noncomputable instance (c d e f g : Fin 2) :
    Decidable (LateGate 8 c d e f g → TailSelected c d e f g) := by
  unfold LateGate TailSelected
  infer_instance

/-- Thirty-two genuinely new tail cases; the old nine-tail certificate
is invoked by late_nine_closed and is not recomputed here. -/
theorem tail_eight_selected : ∀ c d e f g : Fin 2,
    LateGate 8 c d e f g → TailSelected c d e f g := by
  decide +kernel

#print axioms late_nine_closed
#print axioms source73_coordinate
#print axioms source74_coordinate
#print axioms early_selected
#print axioms tail_eight_selected
end W20ScalarT240.Terminal73TwelveEightFifth
