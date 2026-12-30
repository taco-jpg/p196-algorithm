import P196.W20ScalarT240.Terminal56SixSixteenSeventeenIncomingAlgebra
import P196.W20ScalarT240.Terminal61EightHighFifthAlgebra

namespace W20ScalarT240.Terminal56SixSixteenSeventeenEighth
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def fifth61 (d e : Fin 2) : Fin 19 :=
  ⟨10+2*d.val+e.val,by have hd:=d.isLt; have he:=e.isLt; omega⟩

def Joint (d e A C D : Nat) : Prop :=
  (d=0 ∧ e=1 ∧ A=1 ∧ C=1) ∨
  (d=1 ∧ e=0 ∧ A=0 ∧ C=0 ∧ D=0)

private theorem checked_ports : ∀ d e A B C D K : Fin 2,
    1≤d.val+e.val →
    (Terminal61EightHighFifth.row65 16 (fifth61 d e) A B C D).getD 2 0=8 →
    Terminal65ThirteenFourthPorts.Port 8
      ((Terminal61EightHighFifth.row65 16 (fifth61 d e) A B C D).getD 3 0) K.val →
    Joint d.val e.val A.val C.val D.val ∧
      Terminal61EightHighFifth.row65 16 (fifth61 d e) A B C D=[5,13,8,14] ∧
      K.val=1 := by
  have bit (a : Fin 2) : a=0 ∨ a=1 := by
    have h : a.val=0 ∨ a.val=1 := by omega
    rcases h with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  intro d e A B C D K
  rcases bit d with rfl | rfl <;>
    rcases bit e with rfl | rfl <;>
    rcases bit A with rfl | rfl <;>
    rcases bit B with rfl | rfl <;>
    rcases bit C with rfl | rfl <;>
    rcases bit D with rfl | rfl <;>
    rcases bit K with rfl | rfl
  all_goals unfold Joint Terminal65ThirteenFourthPorts.Port
  all_goals decide +kernel

theorem ports (d e A B C D K : Fin 2)
    (positive : 1≤d.val+e.val)
    (third : (Terminal61EightHighFifth.row65 16 (fifth61 d e) A B C D).getD 2 0=8)
    (port : Terminal65ThirteenFourthPorts.Port 8
      ((Terminal61EightHighFifth.row65 16 (fifth61 d e) A B C D).getD 3 0) K.val) :
    Joint d.val e.val A.val C.val D.val ∧
      Terminal61EightHighFifth.row65 16 (fifth61 d e) A B C D=[5,13,8,14] ∧
      K.val=1 :=
  checked_ports d e A B C D K positive third port

theorem high61_third (r : Nat) (h : Terminal61EightHighFifth.Selection 16 1 r) :
    r=8 := by
  simp only [Terminal61EightHighFifth.Selection,List.mem_cons,List.not_mem_nil,
    or_false,Prod.mk.injEq] at h
  omega

theorem low58_one : ∀ l : Fin 2,
    (norm [16,18,14,17,10,9] l.val).2=1 := by decide +kernel

def source60 (m : Fin 2) (s : Fin 19) : List Nat :=
  [11,14,10,7,9,2+m.val,s.val]

theorem bounds60 : ∀ (m : Fin 2) (s : Fin 19) (k : Fin 2),
    if m.val=0 then ((step 60 (source60 m s) k.val).take 6).getD 5 0≤12
    else 3≤((step 60 (source60 m s) k.val).take 6).getD 5 0 := by
  decide +kernel

def source61 (m : Fin 2) (y : Fin 19) : List Nat := [7,6,8,16,11+m.val,y.val]
def row62 (m : Fin 2) (y : Fin 19) (a : Fin 2) : List Nat :=
  (step 61 (source61 m y) a.val).take 6
def row63 (m : Fin 2) (y : Fin 19) (a b : Fin 2) : List Nat :=
  (step 62 (row62 m y a) b.val).take 6
def row64 (m : Fin 2) (y : Fin 19) (a b c : Fin 2) : List Nat :=
  (step 63 (row63 m y a b) c.val).take 6
def row65 (m : Fin 2) (y : Fin 19) (a b c d : Fin 2) : List Nat :=
  (step 64 (row64 m y a b c) d.val).take 5

def Result (m y a c d : Nat) (q62 q63 q64 q65 : List Nat) : Prop :=
  m=1 ∧ y=6 ∧ a=0 ∧ c=0 ∧ d=0 ∧
  q62=[15,12,17,13,5,13] ∧ q63=[7,9,11,12,9,9] ∧
  q64=[15,9,3,5,9,9] ∧ q65=[5,13,8,14,18]

private def Gate (m : Fin 2) (y : Fin 19) (a b c d : Fin 2) : Prop :=
  (if m.val=0 then y.val≤12 else 3≤y.val) →
  (y.val+a.val)/10=1-m.val →
  ((row63 m y a b).getD 5 0+c.val)/10=1-m.val →
  (m.val=1 → ((row64 m y a b c).getD 5 0+d.val)/10=0) →
  16≤(row65 m y a b c d).getD 4 0 →
  Result m.val y.val a.val c.val d.val
    (row62 m y a) (row63 m y a b) (row64 m y a b c) (row65 m y a b c d)

private noncomputable instance (m : Fin 2) (y : Fin 19) (a b c d : Fin 2) :
    Decidable (Gate m y a b c d) := by
  unfold Gate Result
  infer_instance

private theorem cell0_0 : ∀ a b c d : Fin 2, Gate 0 0 a b c d := by
  decide +kernel
private theorem cell0_1 : ∀ a b c d : Fin 2, Gate 0 1 a b c d := by
  decide +kernel
private theorem cell0_2 : ∀ a b c d : Fin 2, Gate 0 2 a b c d := by
  decide +kernel
private theorem cell0_3 : ∀ a b c d : Fin 2, Gate 0 3 a b c d := by
  decide +kernel
private theorem cell0_4 : ∀ a b c d : Fin 2, Gate 0 4 a b c d := by
  decide +kernel
private theorem cell0_5 : ∀ a b c d : Fin 2, Gate 0 5 a b c d := by
  decide +kernel
private theorem cell0_6 : ∀ a b c d : Fin 2, Gate 0 6 a b c d := by
  decide +kernel
private theorem cell0_7 : ∀ a b c d : Fin 2, Gate 0 7 a b c d := by
  decide +kernel
private theorem cell0_8 : ∀ a b c d : Fin 2, Gate 0 8 a b c d := by
  decide +kernel
private theorem cell0_9 : ∀ a b c d : Fin 2, Gate 0 9 a b c d := by
  decide +kernel
private theorem cell0_10 : ∀ a b c d : Fin 2, Gate 0 10 a b c d := by
  decide +kernel
private theorem cell0_11 : ∀ a b c d : Fin 2, Gate 0 11 a b c d := by
  decide +kernel
private theorem cell0_12 : ∀ a b c d : Fin 2, Gate 0 12 a b c d := by
  decide +kernel
private theorem cell0_13 : ∀ a b c d : Fin 2, Gate 0 13 a b c d := by
  decide +kernel
private theorem cell0_14 : ∀ a b c d : Fin 2, Gate 0 14 a b c d := by
  decide +kernel
private theorem cell0_15 : ∀ a b c d : Fin 2, Gate 0 15 a b c d := by
  decide +kernel
private theorem cell0_16 : ∀ a b c d : Fin 2, Gate 0 16 a b c d := by
  decide +kernel
private theorem cell0_17 : ∀ a b c d : Fin 2, Gate 0 17 a b c d := by
  decide +kernel
private theorem cell0_18 : ∀ a b c d : Fin 2, Gate 0 18 a b c d := by
  decide +kernel
private theorem cell1_0 : ∀ a b c d : Fin 2, Gate 1 0 a b c d := by
  decide +kernel
private theorem cell1_1 : ∀ a b c d : Fin 2, Gate 1 1 a b c d := by
  decide +kernel
private theorem cell1_2 : ∀ a b c d : Fin 2, Gate 1 2 a b c d := by
  decide +kernel
private theorem cell1_3 : ∀ a b c d : Fin 2, Gate 1 3 a b c d := by
  decide +kernel
private theorem cell1_4 : ∀ a b c d : Fin 2, Gate 1 4 a b c d := by
  decide +kernel
private theorem cell1_5 : ∀ a b c d : Fin 2, Gate 1 5 a b c d := by
  decide +kernel
private theorem cell1_6 : ∀ a b c d : Fin 2, Gate 1 6 a b c d := by
  decide +kernel
private theorem cell1_7 : ∀ a b c d : Fin 2, Gate 1 7 a b c d := by
  decide +kernel
private theorem cell1_8 : ∀ a b c d : Fin 2, Gate 1 8 a b c d := by
  decide +kernel
private theorem cell1_9 : ∀ a b c d : Fin 2, Gate 1 9 a b c d := by
  decide +kernel
private theorem cell1_10 : ∀ a b c d : Fin 2, Gate 1 10 a b c d := by
  decide +kernel
private theorem cell1_11 : ∀ a b c d : Fin 2, Gate 1 11 a b c d := by
  decide +kernel
private theorem cell1_12 : ∀ a b c d : Fin 2, Gate 1 12 a b c d := by
  decide +kernel
private theorem cell1_13 : ∀ a b c d : Fin 2, Gate 1 13 a b c d := by
  decide +kernel
private theorem cell1_14 : ∀ a b c d : Fin 2, Gate 1 14 a b c d := by
  decide +kernel
private theorem cell1_15 : ∀ a b c d : Fin 2, Gate 1 15 a b c d := by
  decide +kernel
private theorem cell1_16 : ∀ a b c d : Fin 2, Gate 1 16 a b c d := by
  decide +kernel
private theorem cell1_17 : ∀ a b c d : Fin 2, Gate 1 17 a b c d := by
  decide +kernel
private theorem cell1_18 : ∀ a b c d : Fin 2, Gate 1 18 a b c d := by
  decide +kernel

private theorem block0 (y : Fin 19) (a b c d : Fin 2) : Gate 0 y a b c d := by
  have hy : y.val=0 ∨ y.val=1 ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 ∨ y.val=5 ∨ y.val=6 ∨ y.val=7 ∨ y.val=8 ∨ y.val=9 ∨ y.val=10 ∨ y.val=11 ∨ y.val=12 ∨ y.val=13 ∨ y.val=14 ∨ y.val=15 ∨ y.val=16 ∨ y.val=17 ∨ y.val=18 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy
  · have ey : y=(0 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_0 a b c d
  · have ey : y=(1 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_1 a b c d
  · have ey : y=(2 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_2 a b c d
  · have ey : y=(3 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_3 a b c d
  · have ey : y=(4 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_4 a b c d
  · have ey : y=(5 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_5 a b c d
  · have ey : y=(6 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_6 a b c d
  · have ey : y=(7 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_7 a b c d
  · have ey : y=(8 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_8 a b c d
  · have ey : y=(9 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_9 a b c d
  · have ey : y=(10 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_10 a b c d
  · have ey : y=(11 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_11 a b c d
  · have ey : y=(12 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_12 a b c d
  · have ey : y=(13 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_13 a b c d
  · have ey : y=(14 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_14 a b c d
  · have ey : y=(15 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_15 a b c d
  · have ey : y=(16 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_16 a b c d
  · have ey : y=(17 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_17 a b c d
  · have ey : y=(18 : Fin 19) := Fin.ext hy
    subst y
    exact cell0_18 a b c d

private theorem block1 (y : Fin 19) (a b c d : Fin 2) : Gate 1 y a b c d := by
  have hy : y.val=0 ∨ y.val=1 ∨ y.val=2 ∨ y.val=3 ∨ y.val=4 ∨ y.val=5 ∨ y.val=6 ∨ y.val=7 ∨ y.val=8 ∨ y.val=9 ∨ y.val=10 ∨ y.val=11 ∨ y.val=12 ∨ y.val=13 ∨ y.val=14 ∨ y.val=15 ∨ y.val=16 ∨ y.val=17 ∨ y.val=18 := by omega
  rcases hy with hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy | hy
  · have ey : y=(0 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_0 a b c d
  · have ey : y=(1 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_1 a b c d
  · have ey : y=(2 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_2 a b c d
  · have ey : y=(3 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_3 a b c d
  · have ey : y=(4 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_4 a b c d
  · have ey : y=(5 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_5 a b c d
  · have ey : y=(6 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_6 a b c d
  · have ey : y=(7 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_7 a b c d
  · have ey : y=(8 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_8 a b c d
  · have ey : y=(9 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_9 a b c d
  · have ey : y=(10 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_10 a b c d
  · have ey : y=(11 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_11 a b c d
  · have ey : y=(12 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_12 a b c d
  · have ey : y=(13 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_13 a b c d
  · have ey : y=(14 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_14 a b c d
  · have ey : y=(15 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_15 a b c d
  · have ey : y=(16 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_16 a b c d
  · have ey : y=(17 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_17 a b c d
  · have ey : y=(18 : Fin 19) := Fin.ext hy
    subst y
    exact cell1_18 a b c d

theorem certificate (m : Fin 2) (y : Fin 19) (a b c d : Fin 2)
    (incoming : if m.val=0 then y.val≤12 else 3≤y.val)
    (first : (y.val+a.val)/10=1-m.val)
    (third : ((row63 m y a b).getD 5 0+c.val)/10=1-m.val)
    (fourth : m.val=1 → ((row64 m y a b c).getD 5 0+d.val)/10=0)
    (later : 16≤(row65 m y a b c d).getD 4 0) :
    Result m.val y.val a.val c.val d.val
      (row62 m y a) (row63 m y a b) (row64 m y a b c) (row65 m y a b c d) := by
  have hm : m.val=0 ∨ m.val=1 := by omega
  rcases hm with hm | hm
  · have em : m=(0 : Fin 2) := Fin.ext hm
    subst m
    exact block0 y a b c d incoming first third fourth later
  · have em : m=(1 : Fin 2) := Fin.ext hm
    subst m
    exact block1 y a b c d incoming first third fourth later

theorem low63_one : ∀ l : Fin 2, (norm [7,9,11,12,9,9] l.val).2=1 := by
  decide +kernel
theorem low64_zero : ∀ l : Fin 2, (norm [15,9,3,5,9,9] l.val).2=0 := by
  decide +kernel

#print axioms ports
#print axioms high61_third
#print axioms low58_one
#print axioms bounds60
#print axioms certificate
#print axioms low63_one
#print axioms low64_zero
end W20ScalarT240.Terminal56SixSixteenSeventeenEighth
