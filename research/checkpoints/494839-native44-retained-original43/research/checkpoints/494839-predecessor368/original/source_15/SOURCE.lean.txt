import P196.W20ScalarT240.Terminal56SixSixteenSixthSourceAlgebra
import P196.W20ScalarT240.Terminal61EightHighFifthAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSeventeenIncoming
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def low54 (j : Nat) : Nat := if j=0 then 0 else 1
def fifth54 (j : Nat) : Nat := if j=0 then 5 else 14

theorem source55_sixth_image (v : Fin 19) (c : Fin 2) :
    ((step 55 [7,6,3,5,8,v.val] c.val).take 6).getD 5 0=
      v.val%10+(v.val+c.val)%10 := by
  rfl

theorem source55_sixth_inverse (v : Fin 19) (c : Fin 2)
    (cut : (v.val+c.val)/10=0)
    (image : ((step 55 [7,6,3,5,8,v.val] c.val).take 6).getD 5 0=17) :
    v.val=8 ∧ c.val=1 := by
  rw [source55_sixth_image] at image
  have hc := c.isLt
  omega

theorem source54_sixth_image (j : Fin 3) (u : Fin 19) (b : Fin 2) :
    ((step 54 (Terminal56SixSixteenSixthSource.source54 j ++ [u.val]) b.val).take 6).getD 5 0=
      (u.val+low54 j.val)%10+(fifth54 j.val+(u.val+b.val)/10)%10 := by
  have hj : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases hj with hj | hj | hj
  · have ej : j=(0 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have ej : j=(1 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have ej : j=(2 : Fin 3) := Fin.ext hj
    subst j
    rfl

theorem source54_sixth_inverse (j : Fin 3) (u : Fin 19) (b : Fin 2)
    (image : ((step 54 (Terminal56SixSixteenSixthSource.source54 j ++ [u.val]) b.val).take 6).getD 5 0=8) :
    u.val=3 ∨ u.val=12 := by
  rw [source54_sixth_image] at image
  have hu := u.isLt
  have hb := b.isLt
  have quotient : (u.val+b.val)/10=0 ∨ (u.val+b.val)/10=1 := by omega
  by_cases hj : j.val=0
  · simp only [low54,fifth54,hj,↓reduceIte,Nat.add_zero] at image
    rcases quotient with hq | hq <;> omega
  · simp only [low54,fifth54,hj,↓reduceIte] at image
    rcases quotient with hq | hq <;> omega

theorem source54_seventh_image (j : Fin 3) (u v : Fin 19) (b : Fin 2) :
    ((step 54 (Terminal56SixSixteenSixthSource.source54 j ++ [u.val,v.val]) b.val).take 7).getD 6 0=
      (v.val+(u.val+low54 j.val)/10)%10+(u.val+(v.val+b.val)/10)%10 := by
  have hj : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases hj with hj | hj | hj
  · have ej : j=(0 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have ej : j=(1 : Fin 3) := Fin.ext hj
    subst j
    rfl
  · have ej : j=(2 : Fin 3) := Fin.ext hj
    subst j
    rfl

theorem source55_seventh_upper (j : Fin 3) (u v : Fin 19) (b : Fin 2)
    (hu : u.val=3 ∨ u.val=12) :
    ((step 54 (Terminal56SixSixteenSixthSource.source54 j ++ [u.val,v.val]) b.val).take 7).getD 6 0≤13 := by
  rw [source54_seventh_image]
  have hv := v.isLt
  have hb := b.isLt
  have hq : (v.val+b.val)/10≤1 := by omega
  rcases hu with hu | hu <;> omega

def row56 (z : Fin 14) (a : Fin 2) : List Nat :=
  (step 55 [7,6,3,5,8,8,z.val] a.val).take 7
def row57 (z : Fin 14) (a b : Fin 2) : List Nat :=
  (step 56 (row56 z a) b.val).take 6
def row58 (z : Fin 14) (a b c : Fin 2) : List Nat :=
  (step 57 (row57 z a b) c.val).take 6
def row59 (z : Fin 14) (a b c d : Fin 2) : List Nat :=
  (step 58 (row58 z a b c) d.val).take 6
def row60 (z : Fin 14) (a b c d e : Fin 2) : List Nat :=
  (step 59 (row59 z a b c d) e.val).take 6
def row61 (z : Fin 14) (a b c d e f : Fin 2) : List Nat :=
  (step 60 (row60 z a b c d e) f.val).take 5

def Nine (z a c d e : Nat) (q56 q57 q58 q59 q60 q61 : List Nat) : Prop :=
  z=10 ∧ a=1 ∧ c=0 ∧
  q56=[14,12,6,10,16,17,1] ∧ q57=[8,9,7,8,15,9] ∧
  q58=[16,18,14,17,10,9] ∧ q59=[15,16,14,13,9,d] ∧
  q60=[11,14,10,7,9,1+2*d+e] ∧ q61=[7,6,8,16,10+2*d+e]

def Eight (c e f : Nat) (q57 q58 q59 q60 q61 : List Nat) : Prop :=
  c=0 ∧ e=0 ∧ f=0 ∧ q57=[8,9,7,8,15,8] ∧
  q58=[16,18,14,17,10,17] ∧ q59=[15,16,14,13,9,9] ∧
  q60=[11,14,10,7,9,9] ∧ q61=[7,6,8,16,18]

def Gate (z : Fin 14) (a b c d e f : Fin 2) : Prop :=
  (z.val+a.val)/10=1 →
  ((row57 z a b).getD 5 0+c.val)/10=0 →
  ((row59 z a b c d).getD 5 0+e.val)/10=0 →
  ((row60 z a b c d e).getD 5 0+f.val)/10=0 →
  Nine z.val a.val c.val d.val e.val
    (row56 z a) (row57 z a b) (row58 z a b c) (row59 z a b c d)
    (row60 z a b c d e) (row61 z a b c d e f) ∨
  Eight c.val e.val f.val (row57 z a b) (row58 z a b c)
    (row59 z a b c d) (row60 z a b c d e) (row61 z a b c d e f)

set_option synthInstance.maxSize 8192 in
private noncomputable instance (z : Fin 14) (a b c d e f : Fin 2) :
    Decidable (Gate z a b c d e f) := by
  unfold Gate Nine Eight
  infer_instance

/-- New seventh55 column only; no accepted classifier is recomputed. -/
private theorem cell0 : ∀ a b c d e f : Fin 2, Gate 0 a b c d e f := by
  decide +kernel
private theorem cell1 : ∀ a b c d e f : Fin 2, Gate 1 a b c d e f := by
  decide +kernel
private theorem cell2 : ∀ a b c d e f : Fin 2, Gate 2 a b c d e f := by
  decide +kernel
private theorem cell3 : ∀ a b c d e f : Fin 2, Gate 3 a b c d e f := by
  decide +kernel
private theorem cell4 : ∀ a b c d e f : Fin 2, Gate 4 a b c d e f := by
  decide +kernel
private theorem cell5 : ∀ a b c d e f : Fin 2, Gate 5 a b c d e f := by
  decide +kernel
private theorem cell6 : ∀ a b c d e f : Fin 2, Gate 6 a b c d e f := by
  decide +kernel
private theorem cell7 : ∀ a b c d e f : Fin 2, Gate 7 a b c d e f := by
  decide +kernel
private theorem cell8 : ∀ a b c d e f : Fin 2, Gate 8 a b c d e f := by
  decide +kernel
private theorem cell9 : ∀ a b c d e f : Fin 2, Gate 9 a b c d e f := by
  decide +kernel
private theorem cell10 : ∀ a b c d e f : Fin 2, Gate 10 a b c d e f := by
  decide +kernel
private theorem cell11 : ∀ a b c d e f : Fin 2, Gate 11 a b c d e f := by
  decide +kernel
private theorem cell12 : ∀ a b c d e f : Fin 2, Gate 12 a b c d e f := by
  decide +kernel
private theorem cell13 : ∀ a b c d e f : Fin 2, Gate 13 a b c d e f := by
  decide +kernel

theorem certificate (z : Fin 14) (a b c d e f : Fin 2) : Gate z a b c d e f := by
  have hz : z.val=0 ∨ z.val=1 ∨ z.val=2 ∨ z.val=3 ∨ z.val=4 ∨ z.val=5 ∨ z.val=6 ∨ z.val=7 ∨ z.val=8 ∨ z.val=9 ∨ z.val=10 ∨ z.val=11 ∨ z.val=12 ∨ z.val=13 := by omega
  rcases hz with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz | hz
  · have ez : z=(0 : Fin 14) := Fin.ext hz
    subst z
    exact cell0 a b c d e f
  · have ez : z=(1 : Fin 14) := Fin.ext hz
    subst z
    exact cell1 a b c d e f
  · have ez : z=(2 : Fin 14) := Fin.ext hz
    subst z
    exact cell2 a b c d e f
  · have ez : z=(3 : Fin 14) := Fin.ext hz
    subst z
    exact cell3 a b c d e f
  · have ez : z=(4 : Fin 14) := Fin.ext hz
    subst z
    exact cell4 a b c d e f
  · have ez : z=(5 : Fin 14) := Fin.ext hz
    subst z
    exact cell5 a b c d e f
  · have ez : z=(6 : Fin 14) := Fin.ext hz
    subst z
    exact cell6 a b c d e f
  · have ez : z=(7 : Fin 14) := Fin.ext hz
    subst z
    exact cell7 a b c d e f
  · have ez : z=(8 : Fin 14) := Fin.ext hz
    subst z
    exact cell8 a b c d e f
  · have ez : z=(9 : Fin 14) := Fin.ext hz
    subst z
    exact cell9 a b c d e f
  · have ez : z=(10 : Fin 14) := Fin.ext hz
    subst z
    exact cell10 a b c d e f
  · have ez : z=(11 : Fin 14) := Fin.ext hz
    subst z
    exact cell11 a b c d e f
  · have ez : z=(12 : Fin 14) := Fin.ext hz
    subst z
    exact cell12 a b c d e f
  · have ez : z=(13 : Fin 14) := Fin.ext hz
    subst z
    exact cell13 a b c d e f

theorem high61_eighteen_one (b c d : Fin 2) :
    (Terminal61EightHighFifth.row65 16 18 1 b c d).getD 2 0=9 := by
  revert b c d
  decide +kernel

theorem low59_one (l : Fin 2) :
    (norm [15,16,14,13,9,9] l.val).2=1 := by
  revert l
  decide +kernel

theorem low60_zero (l : Fin 2) :
    (norm [11,14,10,7,9,9] l.val).2=0 := by
  revert l
  decide +kernel

#print axioms source55_sixth_inverse
#print axioms source54_sixth_inverse
#print axioms source55_seventh_upper
#print axioms certificate
#print axioms high61_eighteen_one
#print axioms low59_one
#print axioms low60_zero
end W20ScalarT240.Terminal56SixSixteenSeventeenIncoming
