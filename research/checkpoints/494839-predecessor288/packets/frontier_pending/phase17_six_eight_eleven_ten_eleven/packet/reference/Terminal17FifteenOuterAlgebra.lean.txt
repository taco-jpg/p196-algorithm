import P196.W20ScalarT240.Terminal17FifteenFutureAlgebra

namespace W20ScalarT240.Terminal17FifteenOuter
open ExceptionalPrefix Terminal76Boundary Terminal17HighSixth Terminal17FifteenFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def ZeroOutput (t e : Nat) : Prop :=
  (t=2 ∧ e=1) ∨ t=3 ∨ (t=4 ∧ e=0) ∨ t=7 ∨ t=8 ∨ (t=9 ∧ e=0)

def ZeroCases (x a c d t e : Nat) : Prop :=
  ((((x=3 ∧ a=0) ∨ (x=7 ∧ a=1)) ∧ c=1 ∧
    ((d=0 ∧ t=2 ∧ e=1) ∨ (d=1 ∧ t=3)))) ∨
  ((((x=3 ∧ a=1) ∨ (x=8 ∧ a=0)) ∧
    ((c=0 ∧ t=3) ∨ (c=1 ∧ t=4 ∧ e=0))))

def ZeroValues (t e : Nat) : Prop :=
  (t=2 ∧ e=1) ∨ (t=3 ∧ e=0) ∨ (t=3 ∧ e=1) ∨ (t=4 ∧ e=0)

def TwoOutput (t e : Nat) : Prop :=
  (t=10 ∧ e=0) ∨ (e=1 ∧ (t=9 ∨ t=14))

def TwoCases (x a c t e : Nat) : Prop :=
  x=18 ∧ a=1 ∧ ((c=0 ∧ t=9 ∧ e=1) ∨ (c=1 ∧ t=10 ∧ e=0))

def ZeroGate (x : Fin 19) (a b c d e : Fin 2) : Prop :=
  (x.val+a.val)/10=0 →
  ((row19 (3 : Fin 5) x a b).getD 5 0+c.val)/10=1 →
  ZeroOutput ((row21 (3 : Fin 5) x a b c d).getD 4 0) e.val →
  ZeroCases x.val a.val c.val d.val
    ((row21 (3 : Fin 5) x a b c d).getD 4 0) e.val

def TwoGate (x : Fin 19) (a b c d e : Fin 2) : Prop :=
  (x.val+a.val)/10=1 →
  ((row19 (3 : Fin 5) x a b).getD 5 0+c.val)/10=1 →
  TwoOutput ((row21 (3 : Fin 5) x a b c d).getD 4 0) e.val →
  TwoCases x.val a.val c.val
    ((row21 (3 : Fin 5) x a b c d).getD 4 0) e.val

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Fin 19) (a b c d e : Fin 2) :
    Decidable (ZeroGate x a b c d e) := by
  unfold ZeroGate ZeroOutput ZeroCases
  infer_instance

set_option synthInstance.maxSize 4096 in
private noncomputable instance (x : Fin 19) (a b c d e : Fin 2) :
    Decidable (TwoGate x a b c d e) := by
  unfold TwoGate TwoOutput TwoCases
  infer_instance

private theorem zero_cell_0 : ∀ a b c d e : Fin 2,
    ZeroGate (0 : Fin 19) a b c d e := by
  decide +kernel

private theorem zero_cell_1 : ∀ a b c d e : Fin 2,
    ZeroGate (1 : Fin 19) a b c d e := by
  decide +kernel

private theorem zero_cell_2 : ∀ a b c d e : Fin 2,
    ZeroGate (2 : Fin 19) a b c d e := by
  decide +kernel

private theorem zero_cell_3 : ∀ a b c d e : Fin 2,
    ZeroGate (3 : Fin 19) a b c d e := by
  decide +kernel

private theorem zero_cell_4 : ∀ a b c d e : Fin 2,
    ZeroGate (4 : Fin 19) a b c d e := by
  decide +kernel

private theorem zero_cell_5 : ∀ a b c d e : Fin 2,
    ZeroGate (5 : Fin 19) a b c d e := by
  decide +kernel

private theorem zero_cell_6 : ∀ a b c d e : Fin 2,
    ZeroGate (6 : Fin 19) a b c d e := by
  decide +kernel

private theorem zero_cell_7 : ∀ a b c d e : Fin 2,
    ZeroGate (7 : Fin 19) a b c d e := by
  decide +kernel

private theorem zero_cell_8 : ∀ a b c d e : Fin 2,
    ZeroGate (8 : Fin 19) a b c d e := by
  decide +kernel

private theorem zero_cell_9 : ∀ a b c d e : Fin 2,
    ZeroGate (9 : Fin 19) a b c d e := by
  decide +kernel

private theorem zero_cell_10 : ∀ a b c d e : Fin 2,
    ZeroGate (10 : Fin 19) a b c d e := by
  decide +kernel

private theorem zero_cell_11 : ∀ a b c d e : Fin 2,
    ZeroGate (11 : Fin 19) a b c d e := by
  decide +kernel

private theorem zero_cell_12 : ∀ a b c d e : Fin 2,
    ZeroGate (12 : Fin 19) a b c d e := by
  decide +kernel

private theorem zero_cell_13 : ∀ a b c d e : Fin 2,
    ZeroGate (13 : Fin 19) a b c d e := by
  decide +kernel

private theorem zero_cell_14 : ∀ a b c d e : Fin 2,
    ZeroGate (14 : Fin 19) a b c d e := by
  decide +kernel

private theorem zero_cell_15 : ∀ a b c d e : Fin 2,
    ZeroGate (15 : Fin 19) a b c d e := by
  decide +kernel

private theorem zero_cell_16 : ∀ a b c d e : Fin 2,
    ZeroGate (16 : Fin 19) a b c d e := by
  decide +kernel

private theorem zero_cell_17 : ∀ a b c d e : Fin 2,
    ZeroGate (17 : Fin 19) a b c d e := by
  decide +kernel

private theorem zero_cell_18 : ∀ a b c d e : Fin 2,
    ZeroGate (18 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_0 : ∀ a b c d e : Fin 2,
    TwoGate (0 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_1 : ∀ a b c d e : Fin 2,
    TwoGate (1 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_2 : ∀ a b c d e : Fin 2,
    TwoGate (2 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_3 : ∀ a b c d e : Fin 2,
    TwoGate (3 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_4 : ∀ a b c d e : Fin 2,
    TwoGate (4 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_5 : ∀ a b c d e : Fin 2,
    TwoGate (5 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_6 : ∀ a b c d e : Fin 2,
    TwoGate (6 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_7 : ∀ a b c d e : Fin 2,
    TwoGate (7 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_8 : ∀ a b c d e : Fin 2,
    TwoGate (8 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_9 : ∀ a b c d e : Fin 2,
    TwoGate (9 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_10 : ∀ a b c d e : Fin 2,
    TwoGate (10 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_11 : ∀ a b c d e : Fin 2,
    TwoGate (11 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_12 : ∀ a b c d e : Fin 2,
    TwoGate (12 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_13 : ∀ a b c d e : Fin 2,
    TwoGate (13 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_14 : ∀ a b c d e : Fin 2,
    TwoGate (14 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_15 : ∀ a b c d e : Fin 2,
    TwoGate (15 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_16 : ∀ a b c d e : Fin 2,
    TwoGate (16 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_17 : ∀ a b c d e : Fin 2,
    TwoGate (17 : Fin 19) a b c d e := by
  decide +kernel

private theorem two_cell_18 : ∀ a b c d e : Fin 2,
    TwoGate (18 : Fin 19) a b c d e := by
  decide +kernel

theorem zero_certificate (x : Fin 19) (a b c d e : Fin 2) :
    ZeroGate x a b c d e := by
  have values : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by
    have bound := x.isLt
    omega
  rcases values with v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v
  · have eq : x=(0 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_0 a b c d e
  · have eq : x=(1 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_1 a b c d e
  · have eq : x=(2 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_2 a b c d e
  · have eq : x=(3 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_3 a b c d e
  · have eq : x=(4 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_4 a b c d e
  · have eq : x=(5 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_5 a b c d e
  · have eq : x=(6 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_6 a b c d e
  · have eq : x=(7 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_7 a b c d e
  · have eq : x=(8 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_8 a b c d e
  · have eq : x=(9 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_9 a b c d e
  · have eq : x=(10 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_10 a b c d e
  · have eq : x=(11 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_11 a b c d e
  · have eq : x=(12 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_12 a b c d e
  · have eq : x=(13 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_13 a b c d e
  · have eq : x=(14 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_14 a b c d e
  · have eq : x=(15 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_15 a b c d e
  · have eq : x=(16 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_16 a b c d e
  · have eq : x=(17 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_17 a b c d e
  · have eq : x=(18 : Fin 19) := Fin.ext v
    rw [eq]
    exact zero_cell_18 a b c d e

theorem two_certificate (x : Fin 19) (a b c d e : Fin 2) :
    TwoGate x a b c d e := by
  have values : x.val=0 ∨ x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 ∨ x.val=5 ∨ x.val=6 ∨ x.val=7 ∨ x.val=8 ∨ x.val=9 ∨ x.val=10 ∨ x.val=11 ∨ x.val=12 ∨ x.val=13 ∨ x.val=14 ∨ x.val=15 ∨ x.val=16 ∨ x.val=17 ∨ x.val=18 := by
    have bound := x.isLt
    omega
  rcases values with v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v | v
  · have eq : x=(0 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_0 a b c d e
  · have eq : x=(1 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_1 a b c d e
  · have eq : x=(2 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_2 a b c d e
  · have eq : x=(3 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_3 a b c d e
  · have eq : x=(4 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_4 a b c d e
  · have eq : x=(5 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_5 a b c d e
  · have eq : x=(6 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_6 a b c d e
  · have eq : x=(7 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_7 a b c d e
  · have eq : x=(8 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_8 a b c d e
  · have eq : x=(9 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_9 a b c d e
  · have eq : x=(10 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_10 a b c d e
  · have eq : x=(11 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_11 a b c d e
  · have eq : x=(12 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_12 a b c d e
  · have eq : x=(13 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_13 a b c d e
  · have eq : x=(14 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_14 a b c d e
  · have eq : x=(15 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_15 a b c d e
  · have eq : x=(16 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_16 a b c d e
  · have eq : x=(17 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_17 a b c d e
  · have eq : x=(18 : Fin 19) := Fin.ext v
    rw [eq]
    exact two_cell_18 a b c d e

theorem zero_selection_output (t e f g h : Nat)
    (p : TailSelected 0 t e f g h) : ZeroOutput t e := by
  unfold TailSelected ZeroOutput at *
  omega

theorem two_selection_output (t e f g h : Nat)
    (p : TailSelected 2 t e f g h) : TwoOutput t e := by
  unfold TailSelected TwoOutput at *
  omega

theorem zero_cases_values (x a c d t e : Nat) (he : e≤1)
    (p : ZeroCases x a c d t e) : ZeroValues t e := by
  unfold ZeroCases ZeroValues at *
  omega

theorem zero_cases_cover (x a c d t e : Nat)
    (p : ZeroCases x a c d t e) :
    (x=3 ∧ a=0) ∨ (x=3 ∧ a=1) ∨ (x=7 ∧ a=1) ∨ (x=8 ∧ a=0) := by
  unfold ZeroCases at p
  omega

theorem zero_selection_last (t e f g h : Nat)
    (p : TailSelected 0 t e f g h) (v : ZeroValues t e) : g=1 := by
  unfold TailSelected ZeroValues at *
  omega

theorem two_selection_last (x a c t e f g h : Nat)
    (p : TailSelected 2 t e f g h) (v : TwoCases x a c t e) :
    g=0 ∧ h=1 ∧ (c=0 → f=1) ∧
      ((t=9 ∧ e=1 ∧ f=1) ∨ (t=10 ∧ e=0)) := by
  unfold TailSelected TwoCases at *
  omega

def ZeroTail (t e : Nat) (q23 q24 q25 : List Nat) : Prop :=
  (t=2 ∧ e=1 ∧ q23=[16,11,8,10,9] ∧ q24=[14,3,18,1,0] ∧ q25=[8,12,10,1]) ∨
  (t=3 ∧ e=0 ∧ q23=[16,11,8,10,10] ∧ q24=[14,3,18,1,2] ∧ q25=[8,12,10,3]) ∨
  (t=3 ∧ e=1 ∧ q23=[16,11,8,10,11] ∧ q24=[14,3,18,1,4] ∧ q25=[8,12,10,5]) ∨
  (t=4 ∧ e=0 ∧ q23=[16,11,8,10,12] ∧ q24=[14,3,18,1,6] ∧ q25=[8,12,10,7])

set_option synthInstance.maxSize 4096 in
private noncomputable instance (t e : Nat) (q23 q24 q25 : List Nat) :
    Decidable (ZeroTail t e q23 q24 q25) := by
  unfold ZeroTail
  infer_instance

private theorem zero_tail_2_1 : ∀ f h : Fin 2,
    ZeroTail 2 1 (tail23 0 2 1 f)
      (tail24 0 2 1 f 1) (tail25 0 2 1 f 1 h) := by
  decide +kernel

private theorem zero_tail_3_0 : ∀ f h : Fin 2,
    ZeroTail 3 0 (tail23 0 3 0 f)
      (tail24 0 3 0 f 1) (tail25 0 3 0 f 1 h) := by
  decide +kernel

private theorem zero_tail_3_1 : ∀ f h : Fin 2,
    ZeroTail 3 1 (tail23 0 3 1 f)
      (tail24 0 3 1 f 1) (tail25 0 3 1 f 1 h) := by
  decide +kernel

private theorem zero_tail_4_0 : ∀ f h : Fin 2,
    ZeroTail 4 0 (tail23 0 4 0 f)
      (tail24 0 4 0 f 1) (tail25 0 4 0 f 1 h) := by
  decide +kernel

theorem zero_tail_certificate (t : Fin 19) (e f h : Fin 2)
    (v : ZeroValues t.val e.val) :
    ZeroTail t.val e.val (tail23 0 t e f)
      (tail24 0 t e f 1) (tail25 0 t e f 1 h) := by
  rcases v with v | v | v | v
  · have tt : t=(2 : Fin 19) := Fin.ext v.1
    have ee : e=(1 : Fin 2) := Fin.ext v.2
    subst t
    subst e
    exact zero_tail_2_1 f h
  · have tt : t=(3 : Fin 19) := Fin.ext v.1
    have ee : e=(0 : Fin 2) := Fin.ext v.2
    subst t
    subst e
    exact zero_tail_3_0 f h
  · have tt : t=(3 : Fin 19) := Fin.ext v.1
    have ee : e=(1 : Fin 2) := Fin.ext v.2
    subst t
    subst e
    exact zero_tail_3_1 f h
  · have tt : t=(4 : Fin 19) := Fin.ext v.1
    have ee : e=(0 : Fin 2) := Fin.ext v.2
    subst t
    subst e
    exact zero_tail_4_0 f h

private theorem two_tail_ten : ∀ f : Fin 2,
    tail23 2 10 0 f=[16,11,8,15,9] ∧
    tail24 2 10 0 f 0=[14,3,18,10,9] ∧
    tail25 2 10 0 f 0 1=[8,12,10,1] := by
  decide +kernel

theorem two_tail_certificate (t : Fin 19) (e f : Fin 2)
    (v : (t.val=9 ∧ e.val=1 ∧ f.val=1) ∨ (t.val=10 ∧ e.val=0)) :
    tail23 2 t e f=[16,11,8,15,9] ∧
    tail24 2 t e f 0=[14,3,18,10,9] ∧
    tail25 2 t e f 0 1=[8,12,10,1] := by
  rcases v with v | v
  · have tt : t=(9 : Fin 19) := Fin.ext v.1
    have ee : e=(1 : Fin 2) := Fin.ext v.2.1
    have ff : f=(1 : Fin 2) := Fin.ext v.2.2
    subst t
    subst e
    subst f
    exact ⟨rfl,rfl,rfl⟩
  · have tt : t=(10 : Fin 19) := Fin.ext v.1
    have ee : e=(0 : Fin 2) := Fin.ext v.2
    subst t
    subst e
    exact two_tail_ten f

theorem ten_one_future (x a c h : Nat) (q26 q27 q28 q29 : List Nat)
    (p : Terminal25TenFull.Profile x a c h q26 q27 q28 q29) (hx : x=1) :
    a=0 ∧ c=0 ∧ q26=[17,5,1,3] ∧ q27=[14,13,6,4] ∧
      q28=[9,7,13,8] ∧ q29=[17,11,12] := by
  rcases p.2 with s | s | s | s | s | s
  · exact s.2
  · have bad := s.1
    omega
  · have bad := s.1
    omega
  · have bad := s.1
    omega
  · have bad := s.1
    omega
  · have bad := s.1
    omega

#print axioms zero_certificate
#print axioms two_certificate
#print axioms zero_cases_cover
#print axioms zero_tail_certificate
#print axioms two_tail_certificate
#print axioms ten_one_future
end W20ScalarT240.Terminal17FifteenOuter
