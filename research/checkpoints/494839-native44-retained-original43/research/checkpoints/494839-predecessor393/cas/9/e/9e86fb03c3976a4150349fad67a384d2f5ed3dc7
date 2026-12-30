import P196.W20ScalarT240.Terminal21TripleFutureAlgebra

namespace W20ScalarT240.Terminal17LowFourth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row18 (k : Fin 2) (w : Fin 19) (a : Fin 2) : List Nat :=
  (step 17 [10,7,6+2*k.val,w.val] a.val).take 4
def row19 (k : Fin 2) (w : Fin 19) (a b : Fin 2) : List Nat :=
  (step 18 (row18 k w a) b.val).take 4
def row20 (k : Fin 2) (w : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 19 (row19 k w a b) c.val).take 4
def row21 (k : Fin 2) (w : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 20 (row20 k w a b c) d.val).take 3

def FourthCover (k w a : Nat) : Prop :=
  (k=0 ∧ ((w=3 ∧ a=1) ∨ (w=4 ∧ a=0) ∨
    (w=8 ∧ (a=0 ∨ a=1)) ∨ (w=9 ∧ a=0))) ∨
  (k=1 ∧ ((w=11 ∧ (a=0 ∨ a=1)) ∨ (w=12 ∧ (a=0 ∨ a=1)) ∨
    (w=15 ∧ a=1) ∨ (w=16 ∧ (a=0 ∨ a=1)) ∨ (w=17 ∧ a=0)))

/-! The b and d suffixes remain separate and unrestricted in every arm.
The c and e correlations are retained with complete literal output rows. -/
def Profile (k w a b c d e : Nat) (q18 q19 q20 q21 : List Nat) : Prop :=
  (k=0 ∧ w=3 ∧ a=1 ∧ c=1 ∧ e=0 ∧
    q18=[1,15,12,7] ∧ q19=[6,7,9,10] ∧ q20=[12,15,9,1] ∧ q21=[9,5,11]) ∨
  (k=0 ∧ w=4 ∧ a=0 ∧ c=1 ∧ q18=[1,15,12,8] ∧
    q19=[6,7,9,11] ∧ q20=[12,15,9,3] ∧ q21=[9,5,13]) ∨
  (k=0 ∧ w=8 ∧ a=0 ∧ c=1 ∧ e=0 ∧
    q18=[1,15,12,16] ∧ q19=[6,7,9,10] ∧ q20=[12,15,9,1] ∧ q21=[9,5,11]) ∨
  (k=0 ∧ w=8 ∧ a=1 ∧ c=1 ∧ q18=[1,15,12,17] ∧
    q19=[6,7,9,11] ∧ q20=[12,15,9,3] ∧ q21=[9,5,13]) ∨
  (k=0 ∧ w=9 ∧ a=0 ∧ c=1 ∧ e=1 ∧
    q18=[1,15,12,18] ∧ q19=[6,7,9,12] ∧ q20=[12,15,9,5] ∧ q21=[9,5,15]) ∨
  (k=1 ∧ w=11 ∧ a=0 ∧ c=0 ∧ e=0 ∧
    q18=[1,15,17,2] ∧ q19=[6,7,14,10] ∧ q20=[12,15,9,1] ∧ q21=[9,5,11]) ∨
  (k=1 ∧ w=11 ∧ a=1 ∧ c=0 ∧ q18=[1,15,17,3] ∧
    q19=[6,7,14,11] ∧ q20=[12,15,9,3] ∧ q21=[9,5,13]) ∨
  (k=1 ∧ w=12 ∧ a=0 ∧ c=0 ∧ e=1 ∧
    q18=[1,15,17,4] ∧ q19=[6,7,14,12] ∧ q20=[12,15,9,5] ∧ q21=[9,5,15]) ∨
  (k=1 ∧ w=12 ∧ a=1 ∧ e=1-c ∧ q18=[1,15,17,5] ∧
    q19=[6,7,14,13] ∧ q20=[12,15,9,7+c] ∧ q21=[9,5,17+c]) ∨
  (k=1 ∧ w=15 ∧ a=1 ∧ c=0 ∧ e=0 ∧
    q18=[1,15,17,11] ∧ q19=[6,7,14,10] ∧ q20=[12,15,9,1] ∧ q21=[9,5,11]) ∨
  (k=1 ∧ w=16 ∧ a=0 ∧ c=0 ∧ q18=[1,15,17,12] ∧
    q19=[6,7,14,11] ∧ q20=[12,15,9,3] ∧ q21=[9,5,13]) ∨
  (k=1 ∧ w=16 ∧ a=1 ∧ c=0 ∧ e=1 ∧
    q18=[1,15,17,13] ∧ q19=[6,7,14,12] ∧ q20=[12,15,9,5] ∧ q21=[9,5,15]) ∨
  (k=1 ∧ w=17 ∧ a=0 ∧ e=1-c ∧ q18=[1,15,17,14] ∧
    q19=[6,7,14,13] ∧ q20=[12,15,9,7+c] ∧ q21=[9,5,17+c])

private instance (r e : Nat) : Decidable (Terminal21TripleFuture.Entry r e) := by
  unfold Terminal21TripleFuture.Entry
  infer_instance

private instance (k w a b c d e : Nat) (q18 q19 q20 q21 : List Nat) :
    Decidable (Profile k w a b c d e q18 q19 q20 q21) := by
  unfold Profile
  exact (@instDecidableOr _ _ (by infer_instance)
    (@instDecidableOr _ _ (by infer_instance)
    (@instDecidableOr _ _ (by infer_instance)
    (@instDecidableOr _ _ (by infer_instance)
    (@instDecidableOr _ _ (by infer_instance)
    (@instDecidableOr _ _ (by infer_instance)
    (@instDecidableOr _ _ (by infer_instance)
    (@instDecidableOr _ _ (by infer_instance)
    (@instDecidableOr _ _ (by infer_instance)
    (@instDecidableOr _ _ (by infer_instance)
    (@instDecidableOr _ _ (by infer_instance)
    (@instDecidableOr _ _ (by infer_instance)
    (by infer_instance)))))))))))))

def Gate (k : Fin 2) (w : Fin 19) (a b c d e : Fin 2) : Prop :=
  (w.val+a.val)/10=k.val →
  ((row19 k w a b).take 3=[6,7,9] ∨ (row19 k w a b).take 3=[6,7,14]) →
  ((row19 k w a b).getD 3 0+c.val)/10=1 →
  (row20 k w a b c).take 3=[12,15,9] →
  ((row20 k w a b c).getD 3 0+d.val)/10=0 →
  (row21 k w a b c d).take 2=[9,5] →
  Terminal21TripleFuture.Entry ((row21 k w a b c d).getD 2 0) e.val →
  Profile k.val w.val a.val b.val c.val d.val e.val
    (row18 k w a) (row19 k w a b) (row20 k w a b c) (row21 k w a b c d)

private noncomputable instance (k : Fin 2) (w : Fin 19) (a b c d e : Fin 2) :
    Decidable (Gate k w a b c d e) := by
  unfold Gate
  infer_instance

private theorem gate0 : ∀ w : Fin 19, ∀ a b c d e : Fin 2,
    Gate 0 w a b c d e := by
  decide +kernel

private theorem gate1 : ∀ w : Fin 19, ∀ a b c d e : Fin 2,
    Gate 1 w a b c d e := by
  decide +kernel

private theorem bit_cases : ∀ k : Fin 2, k=0 ∨ k=1 := by
  decide +kernel

theorem certificate (k : Fin 2) (w : Fin 19) (a b c d e : Fin 2)
    (cut17 : (w.val+a.val)/10=k.val)
    (q19triple : (row19 k w a b).take 3=[6,7,9] ∨
      (row19 k w a b).take 3=[6,7,14])
    (cut19 : ((row19 k w a b).getD 3 0+c.val)/10=1)
    (q20triple : (row20 k w a b c).take 3=[12,15,9])
    (cut20 : ((row20 k w a b c).getD 3 0+d.val)/10=0)
    (q21pair : (row21 k w a b c d).take 2=[9,5])
    (entry21 : Terminal21TripleFuture.Entry ((row21 k w a b c d).getD 2 0) e.val) :
    Profile k.val w.val a.val b.val c.val d.val e.val
      (row18 k w a) (row19 k w a b) (row20 k w a b c) (row21 k w a b c d) := by
  rcases bit_cases k with rfl | rfl
  · exact gate0 w a b c d e cut17 q19triple cut19 q20triple cut20 q21pair entry21
  · exact gate1 w a b c d e cut17 q19triple cut19 q20triple cut20 q21pair entry21

theorem profile_cover (k w a b c d e : Nat) (q18 q19 q20 q21 : List Nat)
    (profile : Profile k w a b c d e q18 q19 q20 q21) : FourthCover k w a := by
  unfold FourthCover
  rcases profile with p | p | p | p | p | p | p | p | p | p | p | p | p <;> omega

#print axioms certificate
#print axioms profile_cover
end W20ScalarT240.Terminal17LowFourth
