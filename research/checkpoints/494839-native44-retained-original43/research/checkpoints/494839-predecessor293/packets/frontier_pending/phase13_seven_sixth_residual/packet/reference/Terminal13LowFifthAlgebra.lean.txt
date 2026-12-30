import P196.W20ScalarT240.Terminal17LowFourthAlgebra

/-! Pure inverse of the retained phase13 fifth-coordinate diagnostic.
The four complete rows and five separate omitted-suffix bits are retained.
No actual-caps witness or low-dead-end exclusion is assumed in this module. -/
namespace W20ScalarT240.Terminal13LowFifth
open ExceptionalPrefix Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row14 (v : Fin 19) (a : Fin 2) : List Nat :=
  (step 13 [8,6,6,8,v.val] a.val).take 5
def row15 (v : Fin 19) (a b : Fin 2) : List Nat :=
  (step 14 (row14 v a) b.val).take 5
def row16 (v : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 15 (row15 v a b) c.val).take 5
def row17 (v : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 16 (row16 v a b c) d.val).take 4

def FifthCover (k v a : Nat) : Prop :=
  (k=0 ∧ ((v=1 ∧ a=1) ∨ (v=2 ∧ a=0) ∨ (v=3 ∧ a=0) ∨ (v=4 ∧ a=0) ∨ (v=6 ∧ a=0) ∨ (v=6 ∧ a=1) ∨ (v=7 ∧ a=1) ∨ (v=8 ∧ a=1))) ∨
  (k=1 ∧ ((v=12 ∧ a=1) ∨ (v=13 ∧ a=0) ∨ (v=17 ∧ a=0) ∨ (v=17 ∧ a=1)))

/-- The phase14 bit b is unrestricted. Every restriction on c,d,e is
retained in its own literal row branch; omitted bits remain separate. -/
def Profile (k v a b c d e : Nat) (q14 q15 q16 q17 : List Nat) : Prop :=
  (k=0 ∧ v=1 ∧ a=1 ∧ c=1 ∧ e=1 ∧ q14=[17,12,12,16,3] ∧ q15=[8,11,6,10,10] ∧ q16=[17,2,14,1,2] ∧ q17=[10,7,6,3]) ∨
  (k=0 ∧ v=2 ∧ a=0 ∧ c=0 ∧ e=0 ∧ q14=[17,12,12,16,4] ∧ q15=[8,11,6,10,11] ∧ q16=[17,2,14,1,3] ∧ q17=[10,7,6,4]) ∨
  (k=0 ∧ v=3 ∧ a=0 ∧ c=0 ∧ q14=[17,12,12,16,6] ∧ q15=[8,11,6,10,13] ∧ q16=[17,2,14,1,7] ∧ q17=[10,7,6,8]) ∨
  (k=0 ∧ v=3 ∧ a=0 ∧ c=1 ∧ e=0 ∧ q14=[17,12,12,16,6] ∧ q15=[8,11,6,10,13] ∧ q16=[17,2,14,1,8] ∧ q17=[10,7,6,9]) ∨
  (k=0 ∧ v=4 ∧ a=0 ∧ c=0 ∧ e=1 ∧ q14=[17,12,12,16,8] ∧ q15=[8,11,6,10,15] ∧ q16=[17,2,14,1,11] ∧ q17=[10,7,6,3]) ∨
  (k=0 ∧ v=4 ∧ a=0 ∧ c=1 ∧ e=0 ∧ q14=[17,12,12,16,8] ∧ q15=[8,11,6,10,15] ∧ q16=[17,2,14,1,12] ∧ q17=[10,7,6,4]) ∨
  (k=0 ∧ v=6 ∧ a=0 ∧ c=1 ∧ e=1 ∧ q14=[17,12,12,16,12] ∧ q15=[8,11,6,10,10] ∧ q16=[17,2,14,1,2] ∧ q17=[10,7,6,3]) ∨
  (k=0 ∧ v=6 ∧ a=1 ∧ c=0 ∧ e=0 ∧ q14=[17,12,12,16,13] ∧ q15=[8,11,6,10,11] ∧ q16=[17,2,14,1,3] ∧ q17=[10,7,6,4]) ∨
  (k=0 ∧ v=7 ∧ a=1 ∧ c=0 ∧ q14=[17,12,12,16,15] ∧ q15=[8,11,6,10,13] ∧ q16=[17,2,14,1,7] ∧ q17=[10,7,6,8]) ∨
  (k=0 ∧ v=7 ∧ a=1 ∧ c=1 ∧ e=0 ∧ q14=[17,12,12,16,15] ∧ q15=[8,11,6,10,13] ∧ q16=[17,2,14,1,8] ∧ q17=[10,7,6,9]) ∨
  (k=0 ∧ v=8 ∧ a=1 ∧ c=0 ∧ e=1 ∧ q14=[17,12,12,16,17] ∧ q15=[8,11,6,10,15] ∧ q16=[17,2,14,1,11] ∧ q17=[10,7,6,3]) ∨
  (k=0 ∧ v=8 ∧ a=1 ∧ c=1 ∧ e=0 ∧ q14=[17,12,12,16,17] ∧ q15=[8,11,6,10,15] ∧ q16=[17,2,14,1,12] ∧ q17=[10,7,6,4]) ∨
  (k=1 ∧ v=12 ∧ a=1 ∧ c=1 ∧ q14=[17,12,12,17,5] ∧ q15=[8,11,6,11,13] ∧ q16=[17,2,14,3,8] ∧ q17=[10,7,8,11]) ∨
  (k=1 ∧ v=13 ∧ a=0 ∧ c=0 ∧ d=0 ∧ q14=[17,12,12,17,6] ∧ q15=[8,11,6,11,14] ∧ q16=[17,2,14,3,9] ∧ q17=[10,7,8,12]) ∨
  (k=1 ∧ v=17 ∧ a=0 ∧ c=1 ∧ q14=[17,12,12,17,14] ∧ q15=[8,11,6,11,13] ∧ q16=[17,2,14,3,8] ∧ q17=[10,7,8,11]) ∨
  (k=1 ∧ v=17 ∧ a=1 ∧ c=0 ∧ d=0 ∧ q14=[17,12,12,17,15] ∧ q15=[8,11,6,11,14] ∧ q16=[17,2,14,3,9] ∧ q17=[10,7,8,12])

private instance (k w a : Nat) : Decidable (Terminal17LowFourth.FourthCover k w a) := by
  unfold Terminal17LowFourth.FourthCover
  infer_instance

private instance (k v a b c d e : Nat) (q14 q15 q16 q17 : List Nat) :
    Decidable (Profile k v a b c d e q14 q15 q16 q17) := by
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
    (@instDecidableOr _ _ (by infer_instance)
    (@instDecidableOr _ _ (by infer_instance)
    (@instDecidableOr _ _ (by infer_instance)
    (by infer_instance))))))))))))))))

def Gate (k : Fin 2) (v : Fin 19) (a b c d e : Fin 2) : Prop :=
  (v.val+a.val)/10=k.val →
  ((row15 v a b).getD 4 0+c.val)/10=1 →
  Terminal17LowFourth.FourthCover k.val ((row17 v a b c d).getD 3 0) e.val →
  Profile k.val v.val a.val b.val c.val d.val e.val
    (row14 v a) (row15 v a b) (row16 v a b c) (row17 v a b c d)

private noncomputable instance (k : Fin 2) (v : Fin 19) (a b c d e : Fin 2) :
    Decidable (Gate k v a b c d e) := by
  unfold Gate
  infer_instance

private theorem gate0 : ∀ v : Fin 19, ∀ a b c d e : Fin 2,
    Gate 0 v a b c d e := by
  decide +kernel

private theorem gate1 : ∀ v : Fin 19, ∀ a b c d e : Fin 2,
    Gate 1 v a b c d e := by
  decide +kernel

private theorem bit_cases : ∀ k : Fin 2, k=0 ∨ k=1 := by
  decide +kernel

theorem certificate (k : Fin 2) (v : Fin 19) (a b c d e : Fin 2)
    (gate13 : (v.val+a.val)/10=k.val)
    (gate15 : ((row15 v a b).getD 4 0+c.val)/10=1)
    (cover17 : Terminal17LowFourth.FourthCover
      k.val ((row17 v a b c d).getD 3 0) e.val) :
    Profile k.val v.val a.val b.val c.val d.val e.val
      (row14 v a) (row15 v a b) (row16 v a b c) (row17 v a b c d) := by
  rcases bit_cases k with rfl | rfl
  · exact gate0 v a b c d e gate13 gate15 cover17
  · exact gate1 v a b c d e gate13 gate15 cover17

theorem profile_cover (k v a b c d e : Nat) (q14 q15 q16 q17 : List Nat)
    (profile : Profile k v a b c d e q14 q15 q16 q17) : FifthCover k v a := by
  unfold FifthCover
  rcases profile with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p <;> omega

#print axioms certificate
#print axioms profile_cover
end W20ScalarT240.Terminal13LowFifth
