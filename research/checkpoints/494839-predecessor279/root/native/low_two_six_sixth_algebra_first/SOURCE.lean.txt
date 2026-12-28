import P196.W20ScalarT240.Terminal76BoundaryAlgebra
import P196.W20ScalarT240.MovingColumnDeadEnds

/-! Source-family inverse for low13 fifth2/6 and the accepted high dead end.
No graph, numerical diagnostic or saved-arc predicate is used. -/
namespace W20ScalarT240.Terminal13LowTwoSixSixth
open ExceptionalPrefix Terminal76Boundary Terminal73WholeIncoming
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row14 (j : Fin 2) (x : Fin 19) (a : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,2+4*j.val,x.val] a.val).take 6
def row15 (j : Fin 2) (x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 14 (row14 j x a) b.val).take 6
def row16 (j : Fin 2) (x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 15 (row15 j x a b) c.val).take 6
def row17 (j : Fin 2) (x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 16 (row16 j x a b c) d.val).take 5

def SixthCover (j x a : Nat) : Prop :=
  (j=0 ∧ ((x=0 ∧ a=0) ∨ (x=0 ∧ a=1) ∨
    (x=1 ∧ a=0) ∨ (x=1 ∧ a=1) ∨
    (x=5 ∧ a=0) ∨ (x=5 ∧ a=1) ∨ (x=6 ∧ a=0))) ∨
  (j=1 ∧ ((x=9 ∧ a=1) ∨ (x=10 ∧ a=0) ∨ (x=10 ∧ a=1) ∨
    (x=11 ∧ a=0) ∨ (x=11 ∧ a=1) ∨ (x=14 ∧ a=1) ∨
    (x=15 ∧ a=0) ∨ (x=15 ∧ a=1) ∨ (x=16 ∧ a=0)))

set_option synthInstance.maxSize 4096 in
private noncomputable instance (j x a : Nat) : Decidable (SixthCover j x a) := by
  unfold SixthCover
  infer_instance

def Gate (j : Fin 2) (x : Fin 19) (a b c d e : Fin 2) : Prop :=
  (x.val+a.val)/10=j.val →
  ((row15 j x a b).getD 5 0+c.val)/10=0 →
  ((row17 j x a b c d).getD 4 0+e.val)/10=0 →
  SixthCover j.val x.val a.val

private noncomputable instance (j : Fin 2) (x : Fin 19) (a b c d e : Fin 2) :
    Decidable (Gate j x a b c d e) := by
  unfold Gate
  infer_instance

private theorem gate0 : ∀ x : Fin 19, ∀ a b c d e : Fin 2, Gate 0 x a b c d e := by
  decide +kernel

private theorem gate1 : ∀ x : Fin 19, ∀ a b c d e : Fin 2, Gate 1 x a b c d e := by
  decide +kernel

private theorem bit_cases : ∀ j : Fin 2, j=0 ∨ j=1 := by decide +kernel

theorem certificate (j : Fin 2) (x : Fin 19) (a b c d e : Fin 2)
    (cut13 : (x.val+a.val)/10=j.val)
    (cut15 : ((row15 j x a b).getD 5 0+c.val)/10=0)
    (cut17 : ((row17 j x a b c d).getD 4 0+e.val)/10=0) :
    SixthCover j.val x.val a.val := by
  rcases bit_cases j with rfl | rfl
  · exact gate0 x a b c d e cut13 cut15 cut17
  · exact gate1 x a b c d e cut13 cut15 cut17

theorem nine_entry : ∀ a b c d e : Fin 2,
    (9+a.val)/10=1 →
    ((row15 1 9 a b).getD 5 0+c.val)/10=0 →
    ((row17 1 9 a b c d).getD 4 0+e.val)/10=0 →
    a.val=1 ∧ b.val=1 ∧ c.val=1 ∧
    row14 1 9 a=[17,12,12,16,13,9] ∧
    row15 1 9 a b=[8,11,6,10,11,4] := by
  decide +kernel

theorem step13_seventh (x a : Nat) :
    (step 13 [8,6,6,8,6,9,x] a).getD 6 0=x%10+(x+a)%10 := by
  rfl

theorem step14_seventh (y b : Nat) :
    (step 14 [17,12,12,16,13,9,y] b).getD 6 0=
      (y+1)%10+(9+(y+b)/10)%10 := by
  rfl

/-- This is only a scalar attachment to the already accepted generic dead end. -/
theorem high_next_impossible (x y z a b c : Nat)
    (hx : x≤18) (hy : y≤18) (hz : z≤18)
    (ha : a≤1) (hb : b≤1) (hc : c≤1)
    (ga : (x+a)/10=1)
    (ab : y=x%10+(x+a)%10)
    (gb : (y+b)/10=1)
    (bc : z=(y+1)%10)
    (gc : (z+c)/10=1) : False := by
  let s : State := ⟨0,1,1,1,0,1,0⟩
  let r : State := ⟨x/10,a,(y+1)/10,b,z/10,c,(y+b)%10⟩
  have bounded : Bounded r := by
    change x/10≤1 ∧ a≤1 ∧ (y+1)/10≤1 ∧ b≤1 ∧
      z/10≤1 ∧ c≤1 ∧ (y+b)%10≤9
    exact ⟨by omega,ha,by omega,hb,by omega,hc,by omega⟩
  have boundedS : Bounded s :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have column : Column s r x y z := by
    refine ⟨boundedS,bounded,hx,hy,hz,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rfl
    · exact ga.symm
    · simpa only [Nat.add_zero] using ab
    · rfl
    · exact gb.symm
    · simpa only [Nat.add_zero] using bc
    · rfl
    · exact gc.symm
    · rfl
  exact MovingColumnDeadEnds.column_no_high_dead_end s r x y z column
    ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms certificate
#print axioms nine_entry
#print axioms step13_seventh
#print axioms step14_seventh
#print axioms high_next_impossible
end W20ScalarT240.Terminal13LowTwoSixSixth
