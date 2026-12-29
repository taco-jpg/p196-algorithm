import P196.W20ScalarT240.Terminal17FifteenFutureAlgebra
import P196.W20ScalarT240.Terminal21ThirteenLowFourthReduced

namespace W20ScalarT240.Terminal13SevenTenLowHigh
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def u14 (y a : Nat) : Nat := (y+1)%10+(y+a)%10
def v15 (y a b : Nat) : Nat := u14 y a%10+(u14 y a+b)/10
def w16 (y a b c : Nat) : Nat := v15 y a b%10+(v15 y a b+c)%10
def t17 (y a b c d : Nat) : Nat :=
  (w16 y a b c+1)%10+4+(w16 y a b c+d)/10

def row14 (y a : Nat) : List Nat :=
  (step 13 [8,6,6,8,7,10,y] a).take 7
def row15 (y a b : Nat) : List Nat := (step 14 (row14 y a) b).take 7
def row16 (y a b c : Nat) : List Nat := (step 15 (row15 y a b) c).take 7
def row17 (y a b c d : Nat) : List Nat := (step 16 (row16 y a b c) d).take 6

def EarlyCases (y a b c d t : Nat) : Prop :=
  (y=8 ∧ a=1 ∧ c=1 ∧ t=4+d) ∨
  (y=9 ∧ a=0 ∧ b=0 ∧ c=1 ∧ t=4+d) ∨
  (y=9 ∧ a=0 ∧ b=1 ∧ t=5+c)

def EarlyRows (y a b c d : Nat) : Prop :=
  row14 y a=[17,12,12,16,15,0,u14 y a] ∧
  row15 y a b=[8,11,6,10,13,6,v15 y a b] ∧
  row16 y a b c=[17,2,14,1,7,14,w16 y a b c] ∧
  row17 y a b c d=[10,7,6,8,12,t17 y a b c d] ∧
  EarlyCases y a b c d (t17 y a b c d)

set_option synthInstance.maxSize 16384 in
private noncomputable instance (y a b c d : Nat) : Decidable (EarlyRows y a b c d) := by
  unfold EarlyRows EarlyCases
  infer_instance

def EarlyGate (y : Fin 10) (a b c d : Fin 2) : Prop :=
  5≤y.val → (y.val+a.val)/10=0 →
  ((row15 y.val a.val b.val).getD 6 0+c.val)/10=1 →
  EarlyRows y.val a.val b.val c.val d.val

private noncomputable instance (y : Fin 10) (a b c d : Fin 2) :
    Decidable (EarlyGate y a b c d) := by
  unfold EarlyGate
  infer_instance

private theorem early_finite : ∀ y : Fin 10, ∀ a b c d : Fin 2,
    EarlyGate y a b c d := by
  decide +kernel

theorem early_certificate (y : Fin 19) (a b c d : Fin 2)
    (hy : 5≤y.val) (gate13 : (y.val+a.val)/10=0)
    (gate15 : ((row15 y.val a.val b.val).getD 6 0+c.val)/10=1) :
    EarlyRows y.val a.val b.val c.val d.val := by
  have hy10 : y.val<10 := by omega
  exact early_finite ⟨y.val,hy10⟩ a b c d hy gate13 gate15

theorem early_small (y a b c d t : Nat) (hc : c≤1) (hd : d≤1)
    (p : EarlyCases y a b c d t)
    (safe : ¬(y=9 ∧ a=0 ∧ b=1 ∧ c=1)) : t=4 ∨ t=5 := by
  rcases p with p | p | p <;> omega

def SourceCases (y a b c d : Nat) : Prop :=
  (y=8 ∧ a=1 ∧ c=1 ∧ d=1) ∨
  (y=9 ∧ a=0 ∧ b=0 ∧ c=1 ∧ d=1) ∨
  (y=9 ∧ a=0 ∧ b=1 ∧ c=0)

theorem source_when_five (y a b c d : Nat)
    (p : EarlyCases y a b c d 5) : SourceCases y a b c d := by
  unfold SourceCases
  rcases p with p | p | p
  · exact Or.inl ⟨p.1,p.2.1,p.2.2.1,by omega⟩
  · exact Or.inr (Or.inl ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,by omega⟩)
  · exact Or.inr (Or.inr ⟨p.1,p.2.1,p.2.2.1,by omega⟩)

theorem eighth_reduced_ports (a b c d : Nat) (q22 q23 q24 q25 : List Nat)
    (p : Terminal21ThirteenLowFourth.ReducedProfile 8 a b c d q22 q23 q24 q25) :
    a=1 ∧ c=0 ∧ q25=[8,12,10] := by
  rcases p.2.2.2 with h | h | h
  · rcases h.1 with h' | h' <;> omega
  · rcases h.1 with h' | h' <;> omega
  · rcases h.1 with h' | h' | h'
    · omega
    · omega
    · exact ⟨h'.2.1,h.2.1,h.2.2.2.2⟩

def late18 (x e : Nat) : List Nat := (step 17 [10,7,6,8,12,x] e).take 6
def late19 (x e f : Nat) : List Nat := (step 18 (late18 x e) f).take 6
def late20 (x e f g : Nat) : List Nat := (step 19 (late19 x e f) g).take 6
def late21 (x e f g h : Nat) : List Nat := (step 20 (late20 x e f g) h).take 5

def LateRows (x e f g h i j k l : Nat) : Prop :=
  x=5 ∧ e=0 ∧ i+g=1 ∧ k=0 ∧ l=1 ∧ (g=0 → j=1) ∧
  late18 x e=[1,15,12,17,4,11] ∧
  late19 x e f=[6,7,9,11,12,6] ∧
  late20 x e f g=[12,15,9,3,5,13+g] ∧
  late21 x e f g h=[9,5,13,8,9+g]

set_option synthInstance.maxSize 16384 in
private noncomputable instance (x e f g h i j k l : Nat) :
    Decidable (LateRows x e f g h i j k l) := by
  unfold LateRows
  infer_instance

def LateGate (x : Fin 2) (e f g h i j k l : Fin 2) : Prop :=
  ((late19 (4+x.val) e.val f.val).getD 5 0+g.val)/10=0 →
  Terminal17FifteenFuture.TailSelected 2
    ((late21 (4+x.val) e.val f.val g.val h.val).getD 4 0)
    i.val j.val k.val l.val →
  LateRows (4+x.val) e.val f.val g.val h.val i.val j.val k.val l.val

set_option synthInstance.maxSize 16384 in
private noncomputable instance (x : Fin 2) (e f g h i j k l : Fin 2) :
    Decidable (LateGate x e f g h i j k l) := by
  unfold LateGate Terminal17FifteenFuture.TailSelected
  infer_instance

private theorem late_zero : ∀ e f g h i j k l : Fin 2,
    LateGate 0 e f g h i j k l := by
  decide +kernel

private theorem late_one : ∀ e f g h i j k l : Fin 2,
    LateGate 1 e f g h i j k l := by
  decide +kernel

theorem late_certificate (x : Fin 2) (e f g h i j k l : Fin 2) :
    LateGate x e f g h i j k l := by
  have hx : x.val=0 ∨ x.val=1 := by
    have := x.isLt
    omega
  rcases hx with hx | hx
  · have heq : x=0 := Fin.ext hx
    subst x
    exact late_zero e f g h i j k l
  · have heq : x=1 := Fin.ext hx
    subst x
    exact late_one e f g h i j k l

#print axioms early_certificate
#print axioms early_small
#print axioms source_when_five
#print axioms eighth_reduced_ports
#print axioms late_certificate
end W20ScalarT240.Terminal13SevenTenLowHigh
