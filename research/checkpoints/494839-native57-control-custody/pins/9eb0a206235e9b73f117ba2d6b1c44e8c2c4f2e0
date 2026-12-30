import P196.W20ScalarT240.Terminal76BoundaryAlgebra

namespace W20ScalarT240.Terminal5TenSixFourLowSixth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def row6 (x a : Nat) : List Nat :=
  (step 5 [7,10,6,5,4,x] a).take 6
def row7 (x a b : Nat) : List Nat :=
  (step 6 (row6 x a) b).take 6
def row8 (x a b c : Nat) : List Nat :=
  (step 7 (row7 x a b) c).take 6
def row9 (x a b c d : Nat) : List Nat :=
  (step 8 (row8 x a b c) d).take 5
def row10 (x a b c d e : Nat) : List Nat :=
  (step 9 (row9 x a b c d) e).take 5
def row11 (x a b c d e f : Nat) : List Nat :=
  (step 10 (row10 x a b c d e) f).take 5

def Gates (x a b c d e f : Nat) : Prop :=
  (x+a)/10=0 ∧
  ((row7 x a b).getD 5 0+c)/10=0 ∧
  ((row9 x a b c d).getD 4 0+e)/10=1 ∧
  ((row11 x a b c d e f).getD 4 0=11 ∨
   (row11 x a b c d e f).getD 4 0=16)

def SourcePort (x a : Nat) : Prop :=
  (x=0 ∧ a=1) ∨ (x=5 ∧ a=0)

def Selection (x a b c d e f : Nat) : Prop :=
  SourcePort x a ∧ c=0 ∧ e=1 ∧
  row6 x a=[15,0,13,10,8,if x=0 then 1 else 10] ∧
  row7 x a b=[10,6,4,5,9,9] ∧
  row8 x a b c=[1,13,8,10,18,18] ∧
  row9 x a b c d=[5,12,9,10,18] ∧
  row10 x a b c d e=[11,5,0,2,18] ∧
  row11 x a b c d e f=[1,7,5,2,11]

private instance gatesDecidable (x a b c d e f : Nat) :
    Decidable (Gates x a b c d e f) := by
  unfold Gates
  infer_instance

private instance selectionDecidable (x a b c d e f : Nat) :
    Decidable (Selection x a b c d e f) := by
  unfold Selection SourcePort
  infer_instance

private theorem finite_selection :
    ∀ (x : Fin 19) (a b c d e f : Fin 2),
      Gates x.val a.val b.val c.val d.val e.val f.val →
      Selection x.val a.val b.val c.val d.val e.val f.val := by
  decide +kernel

theorem selected (x : Nat) (hx : x≤18) (a b c d e f : Fin 2)
    (gates : Gates x a.val b.val c.val d.val e.val f.val) :
    Selection x a.val b.val c.val d.val e.val f.val :=
  finite_selection ⟨x,by omega⟩ a b c d e f gates

theorem source_width_six_impossible (base x a : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160)
    (port : SourcePort x a) (boundary : x=scalar (base+5)) :
    False := by
  rcases hb with h0 | h80 | h160
  · have tail : scalar (base+5)=4 := by rw [h0]; rfl
    rw [tail] at boundary
    unfold SourcePort at port
    omega
  · have tail : scalar (base+5)=16 := by rw [h80]; rfl
    rw [tail] at boundary
    unfold SourcePort at port
    omega
  · have tail : scalar (base+5)=10 := by rw [h160]; rfl
    rw [tail] at boundary
    unfold SourcePort at port
    omega

#print axioms selected
#print axioms source_width_six_impossible
end W20ScalarT240.Terminal5TenSixFourLowSixth
