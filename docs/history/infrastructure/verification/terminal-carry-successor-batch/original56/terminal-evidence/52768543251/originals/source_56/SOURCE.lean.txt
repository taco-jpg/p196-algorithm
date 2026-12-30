import P196.W20ScalarT240.Terminal5TenSixFourLowSixthAlgebra

namespace W20ScalarT240.Terminal2ElevenFourThirteenLowSeventh
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def row3 (p u a : Nat) : List Nat :=
  (step 2 [3,9,11,p,1,9,u] a).take 7
def row4 (p u a b : Nat) : List Nat :=
  (step 3 (row3 p u a) b).take 7
def row5 (p u a b c : Nat) : List Nat :=
  (step 4 (row4 p u a b) c).take 6

def Gates (p u a b c : Nat) : Prop :=
  (u+a)/10=1 ∧
  ((row3 p u a).getD 6 0+b)/10=0 ∧
  ((row5 p u a b c).getD 5 0=0 ∨ (row5 p u a b c).getD 5 0=5)

def SourcePort (u b : Nat) : Prop :=
  (u=11 ∧ b=0) ∨ (u=15 ∧ b=1)

def Selection (p u a b c : Nat) : Prop :=
  SourcePort u b ∧
  row3 p u a=[9,13,1,6,5,11,if u=11 then 1 else 5] ∧
  row4 p u a b=[0,7,3,12,11,2,if u=11 then 3 else 12] ∧
  row5 p u a b c=[7,10,6,5,4,5] ∧
  ((row4 p u a b).getD 6 0+c)/10=b

private instance gatesDecidable (p u a b c : Nat) :
    Decidable (Gates p u a b c) := by
  unfold Gates
  infer_instance

private instance selectionDecidable (p u a b c : Nat) :
    Decidable (Selection p u a b c) := by
  unfold Selection SourcePort
  infer_instance

private theorem finite_selection :
    ∀ (choice : Fin 2) (u : Fin 19) (a b c : Fin 2),
      Gates (if choice.val=0 then 4 else 13) u.val a.val b.val c.val →
      Selection (if choice.val=0 then 4 else 13) u.val a.val b.val c.val := by
  decide +kernel

theorem selected (p u : Nat) (hp : p=4 ∨ p=13) (hu : u≤18)
    (a b c : Fin 2) (gates : Gates p u a.val b.val c.val) :
    Selection p u a.val b.val c.val := by
  rcases hp with rfl | rfl
  · exact finite_selection ⟨0,by decide⟩ ⟨u,by omega⟩ a b c gates
  · exact finite_selection ⟨1,by decide⟩ ⟨u,by omega⟩ a b c gates

theorem source_width_seven_impossible (base u b : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160)
    (port : SourcePort u b) (boundary : u=scalar (base+2)) :
    False := by
  rcases hb with h0 | h80 | h160
  · have tail : scalar (base+2)=14 := by rw [h0]; rfl
    rw [tail] at boundary
    unfold SourcePort at port
    omega
  · have tail : scalar (base+2)=2 := by rw [h80]; rfl
    rw [tail] at boundary
    unfold SourcePort at port
    omega
  · have tail : scalar (base+2)=8 := by rw [h160]; rfl
    rw [tail] at boundary
    unfold SourcePort at port
    omega

#print axioms selected
#print axioms source_width_seven_impossible
end W20ScalarT240.Terminal2ElevenFourThirteenLowSeventh
