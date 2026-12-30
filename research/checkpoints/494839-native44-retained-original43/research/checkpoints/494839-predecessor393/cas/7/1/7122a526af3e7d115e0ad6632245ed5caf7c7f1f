import P196.W20ScalarT240.Terminal56SixProfileAlgebra
import P196.W20ScalarT240.Terminal65ThirdAlgebra

namespace W20ScalarT240.Terminal57EightFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row58 (y : Fin 19) (a : Fin 2) : List Nat :=
  (step 57 [8,9,7,8,y.val] a.val).take 5
def row59 (y : Fin 19) (a b : Fin 2) : List Nat :=
  (step 58 (row58 y a) b.val).take 5
def row60 (y : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 59 (row59 y a b) c.val).take 5
def row61 (y : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 60 (row60 y a b c) d.val).take 4
def row62 (y : Fin 19) (a b c d e : Fin 2) : List Nat :=
  (step 61 (row61 y a b c d) e.val).take 4
def row63 (y : Fin 19) (a b c d e f : Fin 2) : List Nat :=
  (step 62 (row62 y a b c d e) f.val).take 4
def row64 (y : Fin 19) (a b c d e f g : Fin 2) : List Nat :=
  (step 63 (row63 y a b c d e f) g.val).take 4
def row65 (y : Fin 19) (a b c d e f g h : Fin 2) : List Nat :=
  (step 64 (row64 y a b c d e f g) h.val).take 3

def Future (z c v : Nat) : Prop :=
  (z=8 ∧ c=1 ∧ v=13) ∨ (z=9 ∧ c=0 ∧ v=15)

theorem future_projection (z c v H : Nat)
    (p : Terminal56SixProfile.FuturePort 8 1 6 z c v H) : Future z c v := by
  simp only [Terminal56SixProfile.FuturePort,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at p
  rcases p with p | p | p | p | p | p
  all_goals simp_all [Future]

def Pairs (y a : Nat) : Prop :=
  (y,a)∈[(9,1),(10,0),(10,1),(11,0),(13,0),(14,1),(15,0),(15,1),(17,1)]

private instance (y a : Nat) : Decidable (Pairs y a) := by
  unfold Pairs
  infer_instance

def Port (y a z w C v r : Nat) : Prop :=
  Pairs y a ∧
  ((z=8 ∧ C=1 ∧ w∈[13,14,15,16,17] ∧ v=13 ∧ r∈[4,6,7,8]) ∨
   (z=9 ∧ C=0 ∧ w∈[8,9] ∧ v=15 ∧ r∈[9,14]))

def ArithmeticGate (y a e g h : Nat)
    (q58 q59 q60 q61 q62 q63 q64 q65 : List Nat) : Prop :=
  (y+a)/10=1 →
  q58.getD 0 0=16 → q59.getD 0 0=15 → q60.getD 0 0=11 →
  q61.getD 0 0=7 → q61.getD 1 0=6 →
  q62.getD 0 0=15 → q63.getD 0 0=7 → q64.getD 0 0=15 → q65.getD 0 0=5 →
  Future (q61.getD 2 0) ((q61.getD 3 0+e)/10) (q65.getD 1 0) →
  (q63.getD 2 0+(q63.getD 3 0+g)/10)/10=1 →
  (q64.getD 2 0+(q64.getD 3 0+h)/10)/10=0 →
  Terminal65Third.ThirdValues (q65.getD 1 0) (q65.getD 2 0) →
  (q65.getD 1 0=13 → q65.getD 2 0≠9) →
  Port y a (q61.getD 2 0) (q61.getD 3 0) ((q61.getD 3 0+e)/10)
    (q65.getD 1 0) (q65.getD 2 0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (y a e g h : Nat)
    (q58 q59 q60 q61 q62 q63 q64 q65 : List Nat) :
    Decidable (ArithmeticGate y a e g h q58 q59 q60 q61 q62 q63 q64 q65) := by
  unfold ArithmeticGate Future Terminal65Third.ThirdValues Port Pairs
  infer_instance

def Gate (y : Fin 19) (a b c d e f g h : Fin 2) : Prop :=
  ArithmeticGate y.val a.val e.val g.val h.val
    (row58 y a) (row59 y a b) (row60 y a b c) (row61 y a b c d)
    (row62 y a b c d e) (row63 y a b c d e f)
    (row64 y a b c d e f g) (row65 y a b c d e f g h)

private noncomputable instance (y : Fin 19) (a b c d e f g h : Fin 2) :
    Decidable (Gate y a b c d e f g h) := by
  unfold Gate
  infer_instance

/-- New fifth57 continuation only. Accepted classifiers remain premises. -/
private theorem cell0 : ∀ a b c d e f g h : Fin 2,
    Gate 0 a b c d e f g h := by decide +kernel
private theorem cell1 : ∀ a b c d e f g h : Fin 2,
    Gate 1 a b c d e f g h := by decide +kernel
private theorem cell2 : ∀ a b c d e f g h : Fin 2,
    Gate 2 a b c d e f g h := by decide +kernel
private theorem cell3 : ∀ a b c d e f g h : Fin 2,
    Gate 3 a b c d e f g h := by decide +kernel
private theorem cell4 : ∀ a b c d e f g h : Fin 2,
    Gate 4 a b c d e f g h := by decide +kernel
private theorem cell5 : ∀ a b c d e f g h : Fin 2,
    Gate 5 a b c d e f g h := by decide +kernel
private theorem cell6 : ∀ a b c d e f g h : Fin 2,
    Gate 6 a b c d e f g h := by decide +kernel
private theorem cell7 : ∀ a b c d e f g h : Fin 2,
    Gate 7 a b c d e f g h := by decide +kernel
private theorem cell8 : ∀ a b c d e f g h : Fin 2,
    Gate 8 a b c d e f g h := by decide +kernel
private theorem cell9 : ∀ a b c d e f g h : Fin 2,
    Gate 9 a b c d e f g h := by decide +kernel
private theorem cell10 : ∀ a b c d e f g h : Fin 2,
    Gate 10 a b c d e f g h := by decide +kernel
private theorem cell11 : ∀ a b c d e f g h : Fin 2,
    Gate 11 a b c d e f g h := by decide +kernel
private theorem cell12 : ∀ a b c d e f g h : Fin 2,
    Gate 12 a b c d e f g h := by decide +kernel
private theorem cell13 : ∀ a b c d e f g h : Fin 2,
    Gate 13 a b c d e f g h := by decide +kernel
private theorem cell14 : ∀ a b c d e f g h : Fin 2,
    Gate 14 a b c d e f g h := by decide +kernel
private theorem cell15 : ∀ a b c d e f g h : Fin 2,
    Gate 15 a b c d e f g h := by decide +kernel
private theorem cell16 : ∀ a b c d e f g h : Fin 2,
    Gate 16 a b c d e f g h := by decide +kernel
private theorem cell17 : ∀ a b c d e f g h : Fin 2,
    Gate 17 a b c d e f g h := by decide +kernel
private theorem cell18 : ∀ a b c d e f g h : Fin 2,
    Gate 18 a b c d e f g h := by decide +kernel

theorem certificate (y : Fin 19) (a b c d e f g h : Fin 2) :
    Gate y a b c d e f g h := by
  have casesY : y.val=0 ∨ y.val=1 ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 ∨ y.val=5 ∨ y.val=6 ∨ y.val=7 ∨ y.val=8 ∨ y.val=9 ∨ y.val=10 ∨ y.val=11 ∨ y.val=12 ∨ y.val=13 ∨ y.val=14 ∨ y.val=15 ∨ y.val=16 ∨ y.val=17 ∨ y.val=18 := by omega
  rcases casesY with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy
  · have ey : y=(0 : Fin 19) := Fin.ext hy
    subst y
    exact cell0 a b c d e f g h
  · have ey : y=(1 : Fin 19) := Fin.ext hy
    subst y
    exact cell1 a b c d e f g h
  · have ey : y=(2 : Fin 19) := Fin.ext hy
    subst y
    exact cell2 a b c d e f g h
  · have ey : y=(3 : Fin 19) := Fin.ext hy
    subst y
    exact cell3 a b c d e f g h
  · have ey : y=(4 : Fin 19) := Fin.ext hy
    subst y
    exact cell4 a b c d e f g h
  · have ey : y=(5 : Fin 19) := Fin.ext hy
    subst y
    exact cell5 a b c d e f g h
  · have ey : y=(6 : Fin 19) := Fin.ext hy
    subst y
    exact cell6 a b c d e f g h
  · have ey : y=(7 : Fin 19) := Fin.ext hy
    subst y
    exact cell7 a b c d e f g h
  · have ey : y=(8 : Fin 19) := Fin.ext hy
    subst y
    exact cell8 a b c d e f g h
  · have ey : y=(9 : Fin 19) := Fin.ext hy
    subst y
    exact cell9 a b c d e f g h
  · have ey : y=(10 : Fin 19) := Fin.ext hy
    subst y
    exact cell10 a b c d e f g h
  · have ey : y=(11 : Fin 19) := Fin.ext hy
    subst y
    exact cell11 a b c d e f g h
  · have ey : y=(12 : Fin 19) := Fin.ext hy
    subst y
    exact cell12 a b c d e f g h
  · have ey : y=(13 : Fin 19) := Fin.ext hy
    subst y
    exact cell13 a b c d e f g h
  · have ey : y=(14 : Fin 19) := Fin.ext hy
    subst y
    exact cell14 a b c d e f g h
  · have ey : y=(15 : Fin 19) := Fin.ext hy
    subst y
    exact cell15 a b c d e f g h
  · have ey : y=(16 : Fin 19) := Fin.ext hy
    subst y
    exact cell16 a b c d e f g h
  · have ey : y=(17 : Fin 19) := Fin.ext hy
    subst y
    exact cell17 a b c d e f g h
  · have ey : y=(18 : Fin 19) := Fin.ext hy
    subst y
    exact cell18 a b c d e f g h

def SixthPort (u D y a : Nat) : Prop :=
  (u,D,y,a)∈[
    (2,0,9,1),(11,1,9,1),
    (3,0,10,0),(3,0,10,1),(12,1,10,0),(12,1,10,1),
    (4,0,11,0),(13,1,11,0),
    (6,0,13,0),(15,1,13,0),
    (7,0,14,1),(16,1,14,1),
    (8,0,15,0),(8,0,15,1),(17,1,15,0),(17,1,15,1)]

private instance (u D y a : Nat) : Decidable (SixthPort u D y a) := by
  unfold SixthPort
  infer_instance

/-- The new56 sixth preimage keeps its own cut6 and the distinct57 cut5. -/
theorem source56_inverse : ∀ u : Fin 19, ∀ g a : Fin 2,
    Pairs ((step 56 [14,12,6,10,16,u.val] g.val).getD 4 0) a.val →
    SixthPort u.val ((u.val+g.val)/10)
      ((step 56 [14,12,6,10,16,u.val] g.val).getD 4 0) a.val := by
  decide +kernel

theorem sixth_values (u D y a : Nat) (p : SixthPort u D y a) :
    u∈[2,3,4,6,7,8,11,12,13,15,16,17] ∧ y∈[9,10,11,13,14,15] := by
  simp only [SixthPort,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at p
  rcases p with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  all_goals decide

#print axioms future_projection
#print axioms certificate
#print axioms source56_inverse
#print axioms sixth_values
end W20ScalarT240.Terminal57EightFifth
