import P196.W20ScalarT240.Terminal59EightSixthAlgebra
import P196.W20ScalarT240.Terminal57FiveHighMiddleAlgebra

namespace W20ScalarT240.Terminal57FiveHighSixthForward
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 100000

def Pairs (v c : Nat) : Prop :=
  (v,c)∈[(5,1),(6,0),(7,1),(8,0),(10,1),(11,0),(12,1),(13,0),(13,1),(15,0),(15,1)]

theorem selected_pairs (v c z r : Nat)
    (h : Terminal57FiveHighMiddle.Selection v c z r) : Pairs v c := by
  simp only [Terminal57FiveHighMiddle.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  all_goals
    rcases h with ⟨rfl,rfl,rfl,rfl⟩
    decide

#print axioms selected_pairs

def row58 (w : Nat) (x y : Fin 19) (a : Fin 2) : List Nat :=
  (step 57 [8,9,5,w,x.val,y.val] a.val).take 6
def row59 (w : Nat) (x y : Fin 19) (a b : Fin 2) : List Nat :=
  (step 58 (row58 w x y a) b.val).take 6

def table13 : List (List Nat) :=
  [[4,10,11,12,13,15,16,17,18],[9,12,13,14,17,18],[0,1,2,5,6,9,12,13,14,17,18],[0,1,3,4,5,6,8],[0,1,2,3,4],[0,1,2,3,4,5,6,7,8],[2,3,4,7,8,9,10,11,12,14,15,16],[2,3,4,7,8,9,10,11,13,14,15,16,18],[9,10,11,12,13,14,15,16,17,18],[0,1,2,3,4,9],[],[],[],[],[],[],[],[],[]]
def table17 : List (List Nat) :=
  [[],[],[],[],[],[],[],[],[],[9,10,11,12,13,14,15,16,17],[4,9,10,11,12,13,14,15,16,17],[12,13,14,16,17,18],[0,1,4,5,6,12,13,14,16,17,18],[0,1,3,4,5,7,8],[0,1,2,3,4,5,6,7,9],[0,1,2,3,4,5,6,7,9],[2,3,6,7,8,9,10,11,14,15,16],[2,3,6,7,8,9,10,11,13,14,15,17,18],[9,10,11,12,13,14,15,16,17,18]]

def Allowed (w x y : Nat) : Prop :=
  (w=13 ∧ y∈table13.getD x []) ∨ (w=17 ∧ y∈table17.getD x [])

private def Gate (w carry : Nat) (x y : Fin 19) (a b c : Fin 2) : Prop :=
  (x.val+(y.val+a.val)/10)/10=carry →
  Pairs ((row59 w x y a b).getD 4 0) (((row59 w x y a b).getD 5 0+c.val)/10) →
  Terminal59EightSixth.Restrictions ((row59 w x y a b).getD 4 0)
    (((row59 w x y a b).getD 5 0+c.val)/10) ((row59 w x y a b).getD 5 0) c.val →
  Allowed w x.val y.val

set_option synthInstance.maxSize 8192 in
private noncomputable instance (w carry : Nat) (x y : Fin 19) (a b c : Fin 2) :
    Decidable (Gate w carry x y a b c) := by
  unfold Gate Pairs Terminal59EightSixth.Restrictions Allowed
  infer_instance

private theorem cells13 : ∀ x y : Fin 19, ∀ a b c : Fin 2, Gate 13 0 x y a b c := by
  decide +kernel
private theorem cells17 : ∀ x y : Fin 19, ∀ a b c : Fin 2, Gate 17 1 x y a b c := by
  decide +kernel

theorem certificate (w : Nat) (x y : Fin 19) (a b c : Fin 2)
    (entry : (w=13 ∧ (x.val+(y.val+a.val)/10)/10=0) ∨
      (w=17 ∧ (x.val+(y.val+a.val)/10)/10=1))
    (pair : Pairs ((row59 w x y a b).getD 4 0)
      (((row59 w x y a b).getD 5 0+c.val)/10))
    (future : Terminal59EightSixth.Restrictions ((row59 w x y a b).getD 4 0)
      (((row59 w x y a b).getD 5 0+c.val)/10) ((row59 w x y a b).getD 5 0) c.val) :
    Allowed w x.val y.val := by
  rcases entry with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · exact cells13 x y a b c h pair future
  · exact cells17 x y a b c h pair future

#print axioms certificate
end W20ScalarT240.Terminal57FiveHighSixthForward
