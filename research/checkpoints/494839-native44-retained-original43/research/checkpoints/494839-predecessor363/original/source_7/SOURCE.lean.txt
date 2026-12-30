import P196.W20ScalarT240.Terminal76BoundaryAlgebra
import P196.W20ScalarT240.Terminal65ThirdAlgebra

namespace W20ScalarT240.Terminal61NineLowFifth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def row62 (w x : Fin 19) (a : Fin 2) : List Nat :=
  (step 61 [7,6,9,w.val,x.val] a.val).take 5
def row63 (w x : Fin 19) (a b : Fin 2) : List Nat :=
  (step 62 (row62 w x a) b.val).take 5
def row64 (w x : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 63 (row63 w x a b) c.val).take 5
def row65 (w x : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 w x a b c) d.val).take 4

def CutTwo (q : List Nat) (c : Nat) : Nat :=
  (q.getD 2 0+(q.getD 3 0+(q.getD 4 0+c)/10)/10)/10

def NoDual (s : Nat) (q : List Nat) (b c : Nat) : Prop :=
  (norm q (leftLow s (cut s))).2=1 →
  b=0 → c=0 → (q.getD 4 0+b)%10=9 → False

def SourcePort (r C : Nat) : Prop :=
  (r=9 ∧ C=1) ∨ (r=14 ∧ C=0)

/-- Direct projection of the accepted65 third classifier, not its reevaluation. -/
theorem source65_projection (r A B C v : Nat)
    (h : Terminal65Third.Selection 15 r A B C v) : SourcePort r A := by
  unfold Terminal65Third.Selection at h
  unfold SourcePort
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals omega

def Selection (w x a r : Nat) : Prop :=
  (w,x,a,r)∈[(8,0,0,9),(8,0,1,9),(8,4,1,9),(8,5,0,9),
    (9,0,0,14),(9,2,1,14),(9,4,1,14),(9,7,0,14)]

def ArithmeticGate (w x a c d k : Nat)
    (q62 q63 q64 q65 : List Nat) : Prop :=
  q62.getD 0 0=15 → q63.getD 0 0=7 →
  q64.getD 0 0=15 → q65.getD 0 0=5 →
  CutTwo q63 c=1 → CutTwo q64 d=0 → q65.getD 1 0=15 →
  SourcePort (q65.getD 2 0) ((q65.getD 3 0+k)/10) →
  NoDual 64 q64 d k → Selection w x a (q65.getD 2 0)

set_option synthInstance.maxSize 4096 in
private noncomputable instance (w x a c d k : Nat)
    (q62 q63 q64 q65 : List Nat) :
    Decidable (ArithmeticGate w x a c d k q62 q63 q64 q65) := by
  unfold ArithmeticGate CutTwo NoDual Selection SourcePort
  infer_instance

def Gate (w x : Fin 19) (a b c d k : Fin 2) : Prop :=
  ArithmeticGate w.val x.val a.val c.val d.val k.val
    (row62 w x a) (row63 w x a b) (row64 w x a b c) (row65 w x a b c d)

private noncomputable instance (w x : Fin 19) (a b c d k : Fin 2) :
    Decidable (Gate w x a b c d k) := by
  unfold Gate
  infer_instance

private theorem cell8_0 : ∀ a b c d k : Fin 2,
    Gate 8 0 a b c d k := by decide +kernel
private theorem cell8_1 : ∀ a b c d k : Fin 2,
    Gate 8 1 a b c d k := by decide +kernel
private theorem cell8_2 : ∀ a b c d k : Fin 2,
    Gate 8 2 a b c d k := by decide +kernel
private theorem cell8_3 : ∀ a b c d k : Fin 2,
    Gate 8 3 a b c d k := by decide +kernel
private theorem cell8_4 : ∀ a b c d k : Fin 2,
    Gate 8 4 a b c d k := by decide +kernel
private theorem cell8_5 : ∀ a b c d k : Fin 2,
    Gate 8 5 a b c d k := by decide +kernel
private theorem cell8_6 : ∀ a b c d k : Fin 2,
    Gate 8 6 a b c d k := by decide +kernel
private theorem cell8_7 : ∀ a b c d k : Fin 2,
    Gate 8 7 a b c d k := by decide +kernel
private theorem cell8_8 : ∀ a b c d k : Fin 2,
    Gate 8 8 a b c d k := by decide +kernel
private theorem cell8_9 : ∀ a b c d k : Fin 2,
    Gate 8 9 a b c d k := by decide +kernel
private theorem cell8_10 : ∀ a b c d k : Fin 2,
    Gate 8 10 a b c d k := by decide +kernel
private theorem cell8_11 : ∀ a b c d k : Fin 2,
    Gate 8 11 a b c d k := by decide +kernel
private theorem cell8_12 : ∀ a b c d k : Fin 2,
    Gate 8 12 a b c d k := by decide +kernel
private theorem cell8_13 : ∀ a b c d k : Fin 2,
    Gate 8 13 a b c d k := by decide +kernel
private theorem cell8_14 : ∀ a b c d k : Fin 2,
    Gate 8 14 a b c d k := by decide +kernel
private theorem cell8_15 : ∀ a b c d k : Fin 2,
    Gate 8 15 a b c d k := by decide +kernel
private theorem cell8_16 : ∀ a b c d k : Fin 2,
    Gate 8 16 a b c d k := by decide +kernel
private theorem cell8_17 : ∀ a b c d k : Fin 2,
    Gate 8 17 a b c d k := by decide +kernel
private theorem cell8_18 : ∀ a b c d k : Fin 2,
    Gate 8 18 a b c d k := by decide +kernel

private theorem block8 (x : Fin 19) (a b c d k : Fin 2) :
    Gate 8 x a b c d k := by
  have hx : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by omega
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
  · have ex : x=(0 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_0 a b c d k
  · have ex : x=(1 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_1 a b c d k
  · have ex : x=(2 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_2 a b c d k
  · have ex : x=(3 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_3 a b c d k
  · have ex : x=(4 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_4 a b c d k
  · have ex : x=(5 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_5 a b c d k
  · have ex : x=(6 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_6 a b c d k
  · have ex : x=(7 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_7 a b c d k
  · have ex : x=(8 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_8 a b c d k
  · have ex : x=(9 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_9 a b c d k
  · have ex : x=(10 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_10 a b c d k
  · have ex : x=(11 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_11 a b c d k
  · have ex : x=(12 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_12 a b c d k
  · have ex : x=(13 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_13 a b c d k
  · have ex : x=(14 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_14 a b c d k
  · have ex : x=(15 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_15 a b c d k
  · have ex : x=(16 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_16 a b c d k
  · have ex : x=(17 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_17 a b c d k
  · have ex : x=(18 : Fin 19) := Fin.ext hx
    subst x
    exact cell8_18 a b c d k

private theorem cell9_0 : ∀ a b c d k : Fin 2,
    Gate 9 0 a b c d k := by decide +kernel
private theorem cell9_1 : ∀ a b c d k : Fin 2,
    Gate 9 1 a b c d k := by decide +kernel
private theorem cell9_2 : ∀ a b c d k : Fin 2,
    Gate 9 2 a b c d k := by decide +kernel
private theorem cell9_3 : ∀ a b c d k : Fin 2,
    Gate 9 3 a b c d k := by decide +kernel
private theorem cell9_4 : ∀ a b c d k : Fin 2,
    Gate 9 4 a b c d k := by decide +kernel
private theorem cell9_5 : ∀ a b c d k : Fin 2,
    Gate 9 5 a b c d k := by decide +kernel
private theorem cell9_6 : ∀ a b c d k : Fin 2,
    Gate 9 6 a b c d k := by decide +kernel
private theorem cell9_7 : ∀ a b c d k : Fin 2,
    Gate 9 7 a b c d k := by decide +kernel
private theorem cell9_8 : ∀ a b c d k : Fin 2,
    Gate 9 8 a b c d k := by decide +kernel
private theorem cell9_9 : ∀ a b c d k : Fin 2,
    Gate 9 9 a b c d k := by decide +kernel
private theorem cell9_10 : ∀ a b c d k : Fin 2,
    Gate 9 10 a b c d k := by decide +kernel
private theorem cell9_11 : ∀ a b c d k : Fin 2,
    Gate 9 11 a b c d k := by decide +kernel
private theorem cell9_12 : ∀ a b c d k : Fin 2,
    Gate 9 12 a b c d k := by decide +kernel
private theorem cell9_13 : ∀ a b c d k : Fin 2,
    Gate 9 13 a b c d k := by decide +kernel
private theorem cell9_14 : ∀ a b c d k : Fin 2,
    Gate 9 14 a b c d k := by decide +kernel
private theorem cell9_15 : ∀ a b c d k : Fin 2,
    Gate 9 15 a b c d k := by decide +kernel
private theorem cell9_16 : ∀ a b c d k : Fin 2,
    Gate 9 16 a b c d k := by decide +kernel
private theorem cell9_17 : ∀ a b c d k : Fin 2,
    Gate 9 17 a b c d k := by decide +kernel
private theorem cell9_18 : ∀ a b c d k : Fin 2,
    Gate 9 18 a b c d k := by decide +kernel

private theorem block9 (x : Fin 19) (a b c d k : Fin 2) :
    Gate 9 x a b c d k := by
  have hx : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by omega
  rcases hx with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
  · have ex : x=(0 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_0 a b c d k
  · have ex : x=(1 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_1 a b c d k
  · have ex : x=(2 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_2 a b c d k
  · have ex : x=(3 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_3 a b c d k
  · have ex : x=(4 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_4 a b c d k
  · have ex : x=(5 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_5 a b c d k
  · have ex : x=(6 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_6 a b c d k
  · have ex : x=(7 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_7 a b c d k
  · have ex : x=(8 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_8 a b c d k
  · have ex : x=(9 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_9 a b c d k
  · have ex : x=(10 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_10 a b c d k
  · have ex : x=(11 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_11 a b c d k
  · have ex : x=(12 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_12 a b c d k
  · have ex : x=(13 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_13 a b c d k
  · have ex : x=(14 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_14 a b c d k
  · have ex : x=(15 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_15 a b c d k
  · have ex : x=(16 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_16 a b c d k
  · have ex : x=(17 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_17 a b c d k
  · have ex : x=(18 : Fin 19) := Fin.ext hx
    subst x
    exact cell9_18 a b c d k

theorem certificate (w x : Fin 19) (a b c d k : Fin 2)
    (hw : w.val∈[8,9]) : Gate w x a b c d k := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with hw | hw
  · have ew : w=(8 : Fin 19) := Fin.ext hw
    subst w
    exact block8 x a b c d k
  · have ew : w=(9 : Fin 19) := Fin.ext hw
    subst w
    exact block9 x a b c d k

theorem selected_values (w x a r : Nat) (h : Selection w x a r) :
    (x+a)/10=0 ∧
    ((w=8 ∧ x∈[0,4,5] ∧ r=9) ∨ (w=9 ∧ x∈[0,2,4,7] ∧ r=14)) := by
  simp only [Selection,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  all_goals decide

#print axioms source65_projection
#print axioms certificate
#print axioms selected_values
end W20ScalarT240.Terminal61NineLowFifth
