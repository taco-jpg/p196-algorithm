import P196.W20ScalarT240.Terminal56SixSixteenElevenClosedAlgebra
import P196.W20ScalarT240.Terminal61EightHighFifthAlgebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveHigh61
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem twelve_preimage (v c : Nat) (hv : v≤18) (hc : c≤1)
    (cut5 : (v+c)/10=0) (image : v%10+(v+c)%10=12) :
    v=6 ∧ c=0 := by
  have smallSum : v+c<10 := by omega
  have smallV : v<10 := by omega
  rw [Nat.mod_eq_of_lt smallV,Nat.mod_eq_of_lt smallSum] at image
  omega

theorem high61_third (w C r : Nat)
    (p : Terminal61EightHighFifth.Selection w C r)
    (hw : w=16) (hC : C=1) : r=8 := by
  simp only [Terminal61EightHighFifth.Selection,List.mem_cons,
    List.not_mem_nil,or_false,Prod.mk.injEq] at p
  rcases p with p | p | p | p | p | p
  all_goals omega

def row56 (z : Fin 19) (a : Fin 2) : List Nat :=
  (step 55 [7,6,3,5,8,6,z.val] a.val).take 7

def row57 (z : Fin 19) (a b : Fin 2) : List Nat :=
  (step 56 (row56 z a) b.val).take 6

def row58 (z : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 57 (row57 z a b) c.val).take 6

def row59 (z : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 58 (row58 z a b c) d.val).take 6

def row60 (z : Fin 19) (a b c d e : Fin 2) : List Nat :=
  (step 59 (row59 z a b c d) e.val).take 6

def row61 (z : Fin 19) (a b c d e f : Fin 2) : List Nat :=
  (step 60 (row60 z a b c d e) f.val).take 5

def NoDual60 (q : List Nat) (f k : Nat) : Prop :=
  (norm q (leftLow 60 (cut 60))).2=1 →
  f=0 → k=0 → (q.getD 5 0+f)%10=9 → False

def Gate (z : Fin 19) (a b c d e f k : Fin 2) : Prop :=
  (z.val+a.val)/10=0 →
  (row56 z a).take 6=[14,12,6,10,16,12] →
  (row57 z a b).take 5=[8,9,7,8,10] →
  (row61 z a b c d e f).take 4=[7,6,8,16] →
  ((row57 z a b).getD 5 0+c.val)/10+
    ((row59 z a b c d).getD 5 0+e.val)/10=1 →
  (((row57 z a b).getD 5 0+c.val)/10=0 ∨
    ((row60 z a b c d e).getD 5 0+f.val)/10=0) →
  NoDual60 (row60 z a b c d e) f.val k.val →
  (((row61 z a b c d e f).getD 4 0+k.val)/10=1 ∨
    ((row61 z a b c d e f).getD 4 0=8 ∧ k.val=1) ∨
    ((row61 z a b c d e f).getD 4 0=9 ∧ k.val=0))

set_option synthInstance.maxSize 4096 in
private noncomputable instance (z : Fin 19) (a b c d e f k : Fin 2) :
    Decidable (Gate z a b c d e f k) := by
  unfold Gate NoDual60
  infer_instance

private theorem cell0 : ∀ a b c d e f k : Fin 2, Gate 0 a b c d e f k := by
  decide +kernel
private theorem cell1 : ∀ a b c d e f k : Fin 2, Gate 1 a b c d e f k := by
  decide +kernel
private theorem cell2 : ∀ a b c d e f k : Fin 2, Gate 2 a b c d e f k := by
  decide +kernel
private theorem cell3 : ∀ a b c d e f k : Fin 2, Gate 3 a b c d e f k := by
  decide +kernel
private theorem cell4 : ∀ a b c d e f k : Fin 2, Gate 4 a b c d e f k := by
  decide +kernel
private theorem cell5 : ∀ a b c d e f k : Fin 2, Gate 5 a b c d e f k := by
  decide +kernel
private theorem cell6 : ∀ a b c d e f k : Fin 2, Gate 6 a b c d e f k := by
  decide +kernel
private theorem cell7 : ∀ a b c d e f k : Fin 2, Gate 7 a b c d e f k := by
  decide +kernel
private theorem cell8 : ∀ a b c d e f k : Fin 2, Gate 8 a b c d e f k := by
  decide +kernel
private theorem cell9 : ∀ a b c d e f k : Fin 2, Gate 9 a b c d e f k := by
  decide +kernel
private theorem cell10 : ∀ a b c d e f k : Fin 2, Gate 10 a b c d e f k := by
  decide +kernel
private theorem cell11 : ∀ a b c d e f k : Fin 2, Gate 11 a b c d e f k := by
  decide +kernel
private theorem cell12 : ∀ a b c d e f k : Fin 2, Gate 12 a b c d e f k := by
  decide +kernel
private theorem cell13 : ∀ a b c d e f k : Fin 2, Gate 13 a b c d e f k := by
  decide +kernel
private theorem cell14 : ∀ a b c d e f k : Fin 2, Gate 14 a b c d e f k := by
  decide +kernel
private theorem cell15 : ∀ a b c d e f k : Fin 2, Gate 15 a b c d e f k := by
  decide +kernel
private theorem cell16 : ∀ a b c d e f k : Fin 2, Gate 16 a b c d e f k := by
  decide +kernel
private theorem cell17 : ∀ a b c d e f k : Fin 2, Gate 17 a b c d e f k := by
  decide +kernel
private theorem cell18 : ∀ a b c d e f k : Fin 2, Gate 18 a b c d e f k := by
  decide +kernel
theorem certificate (z : Fin 19) (a b c d e f k : Fin 2) :
    Gate z a b c d e f k := by
  have casesZ : z.val=0 ∨ z.val=1 ∨ z.val=2 ∨ z.val=3 ∨ z.val=4 ∨ z.val=5 ∨ z.val=6 ∨ z.val=7 ∨ z.val=8 ∨ z.val=9 ∨ z.val=10 ∨ z.val=11 ∨ z.val=12 ∨ z.val=13 ∨ z.val=14 ∨ z.val=15 ∨ z.val=16 ∨ z.val=17 ∨ z.val=18 := by omega
  rcases casesZ with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · have ez : z=(0 : Fin 19) := Fin.ext hz
    subst z
    exact cell0 a b c d e f k
  · have ez : z=(1 : Fin 19) := Fin.ext hz
    subst z
    exact cell1 a b c d e f k
  · have ez : z=(2 : Fin 19) := Fin.ext hz
    subst z
    exact cell2 a b c d e f k
  · have ez : z=(3 : Fin 19) := Fin.ext hz
    subst z
    exact cell3 a b c d e f k
  · have ez : z=(4 : Fin 19) := Fin.ext hz
    subst z
    exact cell4 a b c d e f k
  · have ez : z=(5 : Fin 19) := Fin.ext hz
    subst z
    exact cell5 a b c d e f k
  · have ez : z=(6 : Fin 19) := Fin.ext hz
    subst z
    exact cell6 a b c d e f k
  · have ez : z=(7 : Fin 19) := Fin.ext hz
    subst z
    exact cell7 a b c d e f k
  · have ez : z=(8 : Fin 19) := Fin.ext hz
    subst z
    exact cell8 a b c d e f k
  · have ez : z=(9 : Fin 19) := Fin.ext hz
    subst z
    exact cell9 a b c d e f k
  · have ez : z=(10 : Fin 19) := Fin.ext hz
    subst z
    exact cell10 a b c d e f k
  · have ez : z=(11 : Fin 19) := Fin.ext hz
    subst z
    exact cell11 a b c d e f k
  · have ez : z=(12 : Fin 19) := Fin.ext hz
    subst z
    exact cell12 a b c d e f k
  · have ez : z=(13 : Fin 19) := Fin.ext hz
    subst z
    exact cell13 a b c d e f k
  · have ez : z=(14 : Fin 19) := Fin.ext hz
    subst z
    exact cell14 a b c d e f k
  · have ez : z=(15 : Fin 19) := Fin.ext hz
    subst z
    exact cell15 a b c d e f k
  · have ez : z=(16 : Fin 19) := Fin.ext hz
    subst z
    exact cell16 a b c d e f k
  · have ez : z=(17 : Fin 19) := Fin.ext hz
    subst z
    exact cell17 a b c d e f k
  · have ez : z=(18 : Fin 19) := Fin.ext hz
    subst z
    exact cell18 a b c d e f k

#print axioms twelve_preimage
#print axioms high61_third
#print axioms certificate
end W20ScalarT240.Terminal56SixSixteenTwelveHigh61
